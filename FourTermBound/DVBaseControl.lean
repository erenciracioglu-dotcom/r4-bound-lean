module

public import FourTermBound.DVOmissionControl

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
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

open Cubes Cubes.Count
variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

open LiftLaw.ScalarWeight
variable (call : Call p C δ w t I f U) {r : ℝ}
    {V : Progressions A.total} {W : Table I.n 0 → ℂ}

variable {a₁ a₂ c₁ c₂ t₀ : ℝ} {l₁ l₂ l₃ : ℕ}

variable {x' y' : Pt I.n}

include call in
lemma chart_control (hb : B p ≤ b) (hr : 0 ≤ r)
    (he : ∀ i, |normalizedError A x' i-normalizedError A y' i| ≤ r) :
    Controlled b 2 r (cutoff (normalizedError A x')) (cutoff (normalizedError A y')) := by
  have hl := A.big.trans hb
  apply unit_control hl (cutoff_cap _) (cutoff_cap _)
  apply (cutoff_lip _ _ _ hr he).trans
  apply mul_le_mul_of_nonneg_right _ hr
  nlinarith only [hl,call.capacity.trans hb,add_one_le_exp (b^2)]

include call in
lemma base_control (hb : B p ≤ b) (hx : x' ∈ I.sites) (hy : y' ∈ I.sites)
    (hx' : here A x') (hy' : here A y') (hr : 0 ≤ r)
    (he : ∀ i, |normalizedError A x' i-normalizedError A y' i| ≤ r) :
    Controlled b 15 r (base A x') (base A y') := by
  have hl := A.big.trans hb
  rw [rewrite_base hx hx',rewrite_base hy hy']
  have h₀ := Controlled.preserve hr ((abs_of_pos
    (factor_pos (fun i => (A.omitted i).1))).trans_le (omitted_cap call A hb))
  have h₁ := h₀.times (chart_control call hb hr he) hl hr (by decide : 3 < 4) (by decide)
  exact h₁.times (omit_control call hb hr he) hl hr (by decide : 4+1 < 14) (by decide)

include call in
lemma base_inner (h₀ : base A x ≠ 0) : innerSite A x := by
  have he : cutoff (normalizedError A x) ≠ 0 := by
    intro hc
    exact h₀ (by simp [base,hc])
  have hw : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
  intro i
  have ht := cutoff_stop he i
  rw [normalizedError,abs_div,abs_of_pos hw,div_le_iff₀ hw] at ht
  linarith only [ht]

end Segment
end DN
end FourTerm
