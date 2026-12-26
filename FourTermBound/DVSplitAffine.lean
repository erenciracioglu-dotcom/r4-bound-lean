module

public import FourTermBound.DVRestored

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing

/-- An affine form on two lists with no term involving both. -/
def SplitAffine {j n : ℕ} (f : Pt j → Pt n → ℝ) : Prop :=
  ∃ (P : Pt j → ℝ) (Q : Pt n → ℝ), Affine P ∧ Affine Q ∧
    ∀ i v, f i v = P i + Q v

namespace SplitAffine
variable {α : Type} {j n : ℕ} {f g : Pt j → Pt n → ℝ}

lemma left {P : Pt j → ℝ} (h : Affine P) : SplitAffine (fun i (_ : Pt n) => P i) :=
  ⟨_,_,h,Affine.const 0,fun _ _ => (add_zero _).symm⟩

lemma right {Q : Pt n → ℝ} (h : Affine Q) : SplitAffine (fun (_ : Pt j) v => Q v) :=
  ⟨_,_,Affine.const 0,h,fun _ _ => (zero_add _).symm⟩

lemma const (c : ℝ) : SplitAffine (fun (_ : Pt j) (_ : Pt n) => c) := left (Affine.const _)

lemma add (h : SplitAffine f) (h' : SplitAffine g) :
    SplitAffine (fun i v => f i v + g i v) := by
  obtain ⟨P,Q,hp,hq,he⟩ := h
  obtain ⟨U,V,hu,hv,he'⟩ := h'
  exact ⟨_,_,hp.add hu,hq.add hv,fun i v => by dsimp only; rw [he,he',add_add_add_comm]⟩

lemma scale (h : SplitAffine f) (c : ℝ) : SplitAffine (fun i v => c*f i v) := by
  obtain ⟨P,Q,hp,hq,he⟩ := h
  exact ⟨_,_,hp.mul_left c,hq.mul_left c,fun i v => by dsimp only; rw [he,mul_add]⟩

lemma sum (s : Finset α) (f : α → Pt j → Pt n → ℝ) (h : ∀ i, SplitAffine (f i)) :
    SplitAffine (fun x v => ∑ i ∈ s, f i x v) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (j:=j) (n:=n) 0)
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

lemma mixed (h : SplitAffine f) : Mixed f := by
  obtain ⟨P,Q,hp,hq,he⟩ := h
  rw [show f = fun i v => P i + Q v from funext fun i => funext (he i)]
  exact (Mixed.left hp.quadratic).add (Mixed.right hq.quadratic)

lemma product (h : SplitAffine f) (h' : SplitAffine g) : Mixed (fun i v => f i v * g i v) := by
  obtain ⟨P,Q,hp,hq,he⟩ := h
  obtain ⟨U,V,hu,hv,he'⟩ := h'
  simp_rw [he,he']
  exact Mixed.pair hp hu hq hv

theorem joint {m k : ℕ} (X : Pt j → Pt n → Vec m) (Z : Pt j → Pt n → Vec k)
    (hx : ∀ r, SplitAffine fun i v => X i v r) (hz : ∀ r, Mixed fun i v => Z i v r) :
    ∃ G : Joint j n m k, ∀ i v, G.point i v = (X i v,Z i v) := by
  choose A B hA hB he using hx
  let G : Joint j n m k := ⟨fun i r => A r i,fun v r => B r v,Z,hA,hB,hz⟩
  exact ⟨G,fun i v => Prod.ext (funext fun r => (he r i v).symm) rfl⟩

end SplitAffine
end FourTerm
