module

public import FourTermBound.DVAngleMatch

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {m : ℕ} {D : DJ.Expansion F (b^2)}

variable {ok : (β → Pair d k) → Prop}


/-- Two matches in coordinates. First, insert a torus of variables
modulo the vertical kernel. Second, replace its argument preserving
the significant rows and realize the resulting formulas for every
constant shift in the second kernel. No score on the outputs is assumed. -/
def Contact (b r : ℝ) (F : Test d k) (s : Finset β) (a : β → ℝ)
    (X : β → Vec d) (Z : β → Vec k) (ok : (β → Pair d k) → Prop) : Prop :=
  ∃ (D : DJ.Expansion F (b^2)) (m : ℕ)
    (T : Inserted F (hidden D s a X Z) s r m) (θ φ : β → Vec m),
    (∀ i ∈ s, equivalent F (hidden D s a X Z) (X i,Z i) (T.formula i (θ i))) ∧
    T.matched a θ φ ∧ T.outputs a θ φ ok

theorem Contact.transfer (h : Contact b r F s a X Z ok)
    (hb : 100 ≤ b) (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hr : exp (-(b^5)) ≤ r) (hu : r ≤ avg s fun i => a i * F.F (X i) (Z i)) :
    ∃ g, ok g ∧ ∃ v : Vec k, Bounded v 1 ∧
      98*r/100 < avg s fun i => a i * F.F (g i).1 ((g i).2+v) := by
  obtain ⟨D,m,T,θ,φ,hT,hm,ho⟩ := h
  apply T.conclude hs ha _ hm ho
  rw [show 98*r/100+r/100 = 99*r/100 by ring]
  apply (high D hb hs ha hr hu).le.trans_eq
  apply avg.congr
  intro i hi
  exact congrArg (fun x => a i * x) (projected_same F _ (hT i hi))

lemma same (F : Test d k) (H : AddSubgroup (Vec k)) (z : Pair d k) :
    equivalent F H z z := by
  exact ⟨0,H.zero_mem,fun _ => by rw [add_zero]⟩

end Signal
end FourTerm
