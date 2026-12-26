module

public import FourTermBound.DVHatTwist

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

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

namespace LiftLaw
variable (call : Call p C δ w t I f U)

variable {Q : ℕ} {x y : Pt I.n} {h : ℝ} {e : Assign A j q}

variable {M : ℕ}
variable {X Y : Table I.n j} {W : Table I.n j → ℂ}

variable [NeZero q] {v : Code A j q}
variable {u : Vectors A j}

omit [NeZero q] in
lemma two_errors (hb : 100 ≤ b) {i k : ℕ} (hi : 0 < i) (hik : i < k) :
    exp (-(b^k))+exp (-(b^k)) ≤ exp (-(b^i)) := by
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right
    (show 2 ≤ exp b by linarith only [hb,add_one_le_exp b]) (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_monotone (by
    linarith only [power_step hb hik,le_self_pow₀ (show 1 ≤ b by linarith) hi.ne',hb])

omit [NeZero q] in
lemma inner_here (hw : 0 ≤ w) (hx : innerSite A x) : here A x := by
  have h : 0 ≤ chartWidth (B p) w := mul_nonneg (exp_pos _).le hw
  exact fun i => (hx i).trans (by linarith only [h])

omit [NeZero q] in
lemma series_cap (hp : (factors A V e b).Priced b) (u : Vectors A j) :
    ‖(factors A V e b).series (b^30) u‖ ≤ exp (b^22) := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Series.Bundle.phase_norm,mul_one]
  exact hp.mass

omit [NeZero q] in
lemma payment (hb : 100 ≤ b) :
    exp (b^24)*exp (-(b^29))+exp (-(b^40))*exp (b^22) ≤ exp (-(b^13)) := by
  have h : 1 ≤ b := by linarith
  rw [← exp_add,← exp_add]
  apply le_trans _ (two_errors hb (by decide : 0 < 13) (by decide : 13 < 14))
  apply add_le_add <;> apply exp_monotone
  · linarith only [power_step hb (by decide : 24 < 29),pow_le_pow_right₀ h (by decide : 14 ≤ 24),
      one_le_pow₀ h (n:=14)]
  linarith only [power_step hb (by decide : 22 < 40),pow_le_pow_right₀ h (by decide : 14 ≤ 22),
    one_le_pow₀ h (n:=14)]

include call in
theorem point_error (hb : B p ≤ b) (H : DualBounds A b)
    (hW : SmoothWeight A b q W) (hp : (factors A V e b).Priced b) (hx : X ∈ siteCubes I j) :
    ‖W X * outputAvg A V e (observed A X) -
      interpolate A q b W X * (factors A V e b).series (b^30) (observed A X)‖ ≤ exp (-(b^13)) := by
  have hl := A.big.trans hb
  rw [factor_avg e _ b]
  let P := factors A V e b
  let z := observed A X
  let F := interpolate A q b W X
  change ‖W X * P.original z - F * P.series (b^30) z‖ ≤ _
  rw [show W X * P.original z - F * P.series (b^30) z =
    W X * (P.original z-P.series (b^30) z) + (W X-F)*P.series (b^30) z by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply le_trans _ (payment hl)
  apply add_le_add _ (mul_le_mul (interpolation call hl hW hx) (series_cap hp z)
    (norm_nonneg _) (exp_pos _).le)
  by_cases hh : W X = 0
  · rw [hh,norm_zero,zero_mul]
    positivity
  have hz : P.Range (b^6) z := observed_range call H hl hp.order
    (fun s => inner_here call.width.le (hW.support X hx hh s))
  exact mul_le_mul (hW.cap X hx) (hp.error hz) (norm_nonneg _) (exp_pos _).le

end LiftLaw
end DN
end FourTerm
