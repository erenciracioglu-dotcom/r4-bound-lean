module

public import FourTermBound.DVSpatialHit

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j s n a d k : ℕ} {D : System j s n a d k}

def IntegralAffine (f : Pt j → Pt s → Pt n → ℤ) :=
  ∃ L : Line (Args j s n), ∀ i u v, L.eval (args i u v) = f i u v

namespace IntegralAffine
variable {f g : Pt j → Pt s → Pt n → ℤ}

lemma const (c : ℤ) : IntegralAffine (fun (_ : Pt j) (_ : Pt s) (_ : Pt n) => c) :=
  ⟨⟨c,0⟩,fun _ _ _ => by simp [Line.eval]⟩

lemma coord (r : Args j s n) : IntegralAffine (fun i u v => args i u v r) := by
  refine ⟨⟨0,fun t => if t = r then 1 else 0⟩,?_⟩
  intro i u v
  simp [Line.eval,ite_mul]

lemma add (h : IntegralAffine f) (h' : IntegralAffine g) :
    IntegralAffine (fun i u v => f i u v + g i u v) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨R,hR⟩ := h'
  refine ⟨⟨L.c+R.c,L.l+R.l⟩,?_⟩
  intro i u v
  simp only [← hL,← hR,Line.eval,Pi.add_apply,add_mul,sum_add_distrib]
  ring

lemma scale (h : IntegralAffine f) (c : ℤ) :
    IntegralAffine (fun i u v => c*f i u v) := by
  obtain ⟨L,hL⟩ := h
  refine ⟨⟨c*L.c,fun t => c*L.l t⟩,?_⟩
  intro i u v
  simp only [← hL,Line.eval,mul_add,mul_sum,mul_assoc]

lemma sub (h : IntegralAffine f) (h' : IntegralAffine g) :
    IntegralAffine (fun i u v => f i u v - g i u v) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (h'.scale (-1))

lemma sum {α : Type} (S : Finset α) (f : α → Pt j → Pt s → Pt n → ℤ)
    (h : ∀ r, IntegralAffine (f r)) : IntegralAffine (fun i u v => ∑ r ∈ S, f r i u v) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (j:=j) (s:=s) (n:=n) 0)
  | @insert i S hi ih => simpa only [sum_insert hi] using (h i).add ih

lemma site (D : System j s n a d k) (r : Pt D.m) (l : Fin j) :
    IntegralAffine (fun (_ : Pt j) u v => D.site r u v l) := by
  refine (const _).add (sum _ _ (fun t => scale ?_ ((D.L l).l t)))
  rcases t with t | t | t
  · exact const (r t)
  · exact coord (.inr (.inl t))
  · exact coord (.inr (.inr t))

end IntegralAffine

lemma Inverse.lines (W : Inverse D) (t : Pt D.m) :
    ∃ L : Fin D.m → Line (Args j s n), ∀ i u v,
      (fun r => (L r).eval (args i u v)) = W.param i u v t := by
  have h (r : Fin D.m) : IntegralAffine (fun i u v => W.param i u v t r) := by
    unfold param project
    refine (IntegralAffine.const _).add (IntegralAffine.sum _ _ (fun l => ?_))
    exact ((IntegralAffine.coord (.inl l)).sub
      (IntegralAffine.site D (D.base+times D.h t) l)).scale (W.T r l)
  choose L hL using h
  exact ⟨L,fun i u v => funext fun r => hL r i u v⟩

end DQ
end FourTerm
