module

public import FourTermBound.DVBaseControl
public import FourTermBound.DVAssignTags

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable {J : Segment A b} {R : Drawn A} (h : RealSize p A.a)

open Cubes Cubes.Count
variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

open LiftLaw.ScalarWeight
variable (call : Call p C δ w t I f U) {r : ℝ}
    {V : Progressions A.total} {W : Table I.n 0 → ℂ}

variable {a₁ a₂ c₁ c₂ t₀ : ℝ} {l₁ l₂ l₃ : ℕ}

variable {x' y' : Pt I.n}

namespace Smooth
variable (S : J.Smooth R (b^3))

lemma real_control (J : Segment A b) (R : Drawn A) (hr : 0 ≤ r)
    (he : ∀ i, |normalizedError A x' i-normalizedError A y' i| ≤ r) :
    Controlled b 14 r (J.realMass R h x') (J.realMass R h y') := by
  have hl := A.big.trans J.room
  have hc (x : Pt I.n) : |J.realMass R h x| ≤ exp (b^14) :=
    (R.D.massAt_cap J.paired h J.room _).trans (increase hl (by decide))
  refine ⟨hc x',hc y',?_⟩
  apply (R.D.massAt_lip J.paired h J.room (mul_nonneg (exp_pos _).le hr)
    (fun i => A.norm i _ _ _ hr he)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr
  apply le_trans _ (two_cost hl (by decide : 13 < 14) (by decide : 10 < 14))
  exact mul_le_mul_of_nonneg_left
    (exp_monotone (pow_le_pow_left₀ (by linarith only [A.big]) J.room 10)) (exp_pos _).le

include call in
lemma spatial_control (hr : 0 ≤ r)
    (he : ∀ i, |normalized I x' i-normalized I y' i| ≤ r) :
    Controlled b 98 r (S.spatial (normalized I x')) (S.spatial (normalized I y')) := by
  have h₁ := Controlled.preserve hr
    ((abs_of_nonneg (J.plane R).jac_nn).trans_le (J.safe R call).jac)
  have hv := S.ramp.lip _ _ _ hr he
  rw [← pow_mul] at hv
  have hl := A.big.trans J.room
  exact h₁.times (unit_control hl (S.ramp.cap _) (S.ramp.cap _) hv)
    hl hr (by decide : 13 < 97) (by decide)

def front (x : Pt I.n) :=
  base A x * (S.spatial (normalized I x) * J.realMass R h x) / A.μ

include call in
lemma front_control (hm : exp (-(b^6)) ≤ A.μ) (hx : x' ∈ I.sites) (hy : y' ∈ I.sites)
    (hx' : here A x') (hy' : here A y') (hr : 0 ≤ r)
    (hs : ∀ i, |normalized I x' i-normalized I y' i| ≤ r)
    (he : ∀ i, |normalizedError A x' i-normalizedError A y' i| ≤ r) :
    Controlled b 104 r (S.front h x') (S.front h y') := by
  have hl := A.big.trans J.room
  have hi := inv_anti₀ (exp_pos _) hm
  rw [exp_neg,inv_inv] at hi
  have ht := Controlled.preserve hr ((abs_of_pos (inv_pos.mpr
    ((exp_pos _).trans_le hm))).trans_le hi)
  have hv := (S.spatial_control call hr hs).times (real_control h J R hr he) hl hr
    (by decide : 98 < 99) (by decide)
  have h₀ := (base_control call J.room hx hy hx' hy' hr he).times hv hl hr
    (by decide : 15 < 101) (by decide)
  unfold front
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h₀.times ht hl hr (by decide : 101+1 < 103) (by decide)

end Smooth
end Segment
end DN
end FourTerm
