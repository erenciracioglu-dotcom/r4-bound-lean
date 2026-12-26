module

public import FourTermBound.DVAxes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory DT CX
attribute [local irreducible] K E B P T rank
namespace DS

variable {n r m a k : ℕ}
    {f g : Pt n → Pt r → ℝ}

def JointAffine (f : Pt n → Pt r → ℝ) : Prop :=
  ∃ (X : Pt n → ℝ) (Y : Pt r → ℝ), Affine X ∧ Affine Y ∧ ∀ i j, f i j = X i + Y j

namespace JointAffine

lemma left {x : Pt n → ℝ} (hx : Affine x) : JointAffine (fun i (_ : Pt r) => x i) :=
  ⟨x,fun _ => 0,hx,Affine.const _,by simp⟩

lemma right {y : Pt r → ℝ} (hy : Affine y) : JointAffine (fun (_ : Pt n) j => y j) :=
  ⟨fun _ => 0,y,Affine.const _,hy,by simp⟩

lemma const (c : ℝ) : JointAffine (fun (_ : Pt n) (_ : Pt r) => c) := left (Affine.const c)

lemma add (hf : JointAffine f) (hg : JointAffine g) : JointAffine (fun i j => f i j + g i j) := by
  obtain ⟨x,y,hx,hy,h⟩ := hf
  obtain ⟨u,v,hu,hv,e⟩ := hg
  exact ⟨_,_,hx.add hu,hy.add hv,fun i j => by simp only [h,e];ring⟩

lemma mul (hf : JointAffine f) (c : ℝ) : JointAffine (fun i j => c*f i j) := by
  obtain ⟨x,y,hx,hy,h⟩ := hf
  exact ⟨_,_,hx.mul_left c,hy.mul_left c,fun i j => by simp only [h,mul_add]⟩

lemma sum {α : Type} (s : Finset α) (g : α → Pt n → Pt r → ℝ)
    (h : ∀ j, JointAffine (g j)) : JointAffine (fun x y => ∑ j ∈ s, g j x y) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (n:=n) (r:=r) 0)
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

lemma pair (hf : JointAffine f) (hg : JointAffine g) : Mixed (fun i j => f i j * g i j) := by
  obtain ⟨x,y,hx,hy,h⟩ := hf
  obtain ⟨u,v,hu,hv,e⟩ := hg
  simp_rw [h,e]
  exact Mixed.pair hx hu hy hv

lemma mixed (hf : JointAffine f) : Mixed f := by
  simpa only [mul_one] using hf.pair (const 1)

end JointAffine
end DS
end FourTerm
