module

public import FourTermBound.DVQuadraticMesh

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

open Matrix Cubes Cubes.Count FiberSum FiberSum.Split FiberSum.LinearMesh DM
variable {j : ℕ} {Y : ℝ}

namespace CoeffRow
variable (R : CoeffRow p n) {X X' : Table n j} {e : Moving j × Bool → Fin n}

namespace Valid
variable {R} (h : R.Valid e X b)
include h

lemma cost : exp (79*(2*b^6+3)) ≤ exp (b^8) := by
  rw [exp_le_exp]
  have hp : 1 ≤ b := by linarith only [h.big]
  linarith only [power_step h.big (by decide : 6 < 7),power_step h.big (by decide : 7 < 8),
    one_le_pow₀ hp (n:=6)]

lemma cost_cap : exp (8*(2*b^6+3)) ≤ exp (b^8) := by
  apply le_trans _ h.cost
  apply exp_monotone
  linarith only [show 0 ≤ b^6 by positivity]

lemma card : (Fintype.card (Mono n):ℝ) ≤ 4*b^2 := by
  apply (Nat.cast_le (α:=ℝ) |>.mpr mon_count).trans
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have hc : (n:ℝ)+1 ≤ 2*b := by linarith only [h.dim,h.big]
  exact (pow_le_pow_left₀ (by positivity) hc 2).trans_eq (by ring)

lemma error : exp ((83+12*Fintype.card (Mono n))*(2*b^6+3))*(6*sigma p) ≤ exp (-(b^90)) := by
  have ht : 1 ≤ b := by linarith only [h.big]
  have hq : 83+12*(Fintype.card (Mono n):ℝ) ≤ 131*b^2 := by
    linarith only [h.card,one_le_pow₀ ht (n:=2)]
  have hs : 2*b^6+3 ≤ 5*b^6 := by linarith only [one_le_pow₀ ht (n:=6)]
  have hh := mul_le_mul hq hs (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp 6] : 6 ≤ exp 6) (show 0 ≤ sigma p from (exp_pos _).le))
      (exp_pos _).le).trans
  rw [sigma,← exp_add,← exp_add,exp_le_exp]
  linarith only [hh,h.late,power_step h.big (by decide : 8 < 9),power_step h.big (by decide : 9 < 90),
    power_step h.big (by decide : 90 < 100),one_le_pow₀ ht (n:=8)]

lemma real_error : exp (79*(2*b^6+3))*(Fintype.card (Free (slot h.inj))*(6*sigma p*3)) ≤
    exp (-(b^90)) := by
  have hc : Fintype.card (Free (slot h.inj)) ≤ Fintype.card (Mono n) :=
    Fintype.card_le_of_injective (incl _) Subtype.val_injective
  have hh := h.error
  apply le_trans _ hh
  rw [mul_comm (6*sigma p) 3,← mul_assoc (Fintype.card _ : ℝ),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (exp_pos _).le)
  have hh' : (Fintype.card (Free (slot h.inj)):ℝ)*3 ≤ exp (3*Fintype.card (Mono n)) := by
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr hc,add_one_le_exp (3*Fintype.card (Mono n))]
  apply (mul_le_mul_of_nonneg_left hh' (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Mono n)),show 0 ≤ b^6 by positivity,
    show 0 ≤ (Fintype.card (Mono n):ℝ)*b^6 by positivity]

end Valid
end CoeffRow
end DN
end FourTerm
