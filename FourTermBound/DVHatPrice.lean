module

public import FourTermBound.DVHatCubes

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

include call in
lemma grid_count (A : Chart p w U) (hj : j ≤ 3) (hb : B p ≤ b)
    (hq : (q:ℝ) ≤ exp (b^6)) :
    ((codes A j q b).card:ℝ) ≤ exp (b^48) := by
  have hl := A.big.trans hb
  have hj' : (Fintype.card (Face j):ℝ) ≤ 8 := by
    rw [Fintype.card_finset,Fintype.card_fin]
    interval_cases j <;> norm_num
  rw [codes,Hat.count,Hat.count,Nat.cast_pow,Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (label_price hl hq) _) _).trans
  rw [← exp_nat_mul,← exp_nat_mul]
  apply exp_monotone
  apply (mul_le_mul hj' (mul_le_mul_of_nonneg_right (slots_small A hb call) (by positivity))
    (by positivity) (by norm_num)).trans
  nlinarith only [power_step hl (by decide : 47 < 48),show 0 ≤ b^47 by positivity]

include call in
lemma coarse_sum (hj : j ≤ 3) (hb : B p ≤ b) (hW : SmoothWeight A b q W) :
    ∑ v ∈ codes A j q b, ‖coarse A b W v‖ ≤ exp (b^49) := by
  apply (sum_le_sum fun v _ =>
    Hat.sample_cap (kernelAt (q:=q) A b) hW.cap (exp_pos _).le v).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (grid_count call A hj hb hW.size) (exp_pos _).le).trans
  rw [← exp_add]
  have hl := A.big.trans hb
  have h : 1 ≤ b := by linarith
  exact exp_monotone (by
    linarith only [power_step hl (by decide : 48 < 49),pow_le_pow_right₀ h (by decide : 24 ≤ 48),
      one_le_pow₀ h (n:=24)])

end LiftLaw
end DN
end FourTerm
