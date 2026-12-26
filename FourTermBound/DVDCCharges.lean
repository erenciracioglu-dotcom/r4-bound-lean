module

public import FourTermBound.DVDCGridScale

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {h : G} {R η v p : ℝ}

variable {s : Finset (Fin q)} {i : Fin q} {Y : Fin q → G} {W : G → ℝ} {ρ : ℝ}

variable {σ : ℝ}

variable {H L : ℝ}

variable (hh : 2 ≤ H) (hl : 2 ≤ L)

def allowance (H : ℝ) := 1+2*H⁻¹
include hh
lemma allowance_large : 1 ≤ allowance H := le_add_of_nonneg_right (by positivity)

lemma log_allowance : H⁻¹ ≤ log (allowance H) := by
  have hp : 0 < H := by linarith only [hh]
  have hu := zero_lt_one.trans_le (allowance_large hh)
  have ha := log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [log_inv] at ha
  have he : (allowance H)⁻¹ ≤ 1-H⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hu,allowance]
    field_simp
    linarith only [hh]
  linarith only [he,ha]

lemma down : exp (-H) ≤ H⁻¹ := by
  rw [exp_neg]
  exact inv_anti₀ (by positivity) (by linarith only [add_one_le_exp H])

lemma cap_order : exp L ≤ allowance H ^ order H L := by
  rw [← log_le_log_iff (exp_pos _) (pow_pos (zero_lt_one.trans_le (allowance_large hh)) _),
    log_exp,log_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_allowance hh) (Nat.cast_nonneg _))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact order_low

include hl
lemma fees : Fees (order H L) (exp (2*L)) H⁻¹ (exp (-depth H L)) (exp (-(depth H L)^2)) := by
  refine ⟨order_pos hh hl,one_le_exp_iff.mpr (by positivity),by positivity,?_,?_⟩
  · rw [← exp_nat_mul,← exp_add]
    exact (exp_monotone (by linarith only [room hh hl,hh])).trans (down hh)
  rw [← exp_nat_mul,← exp_add]
  exact (exp_monotone (by linarith only [longer hh hl])).trans (down hh)

lemma old_cap : exp (2*L)^order H L ≤ exp (depth H L) := by
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [room hh hl,hh]

lemma depth_small : exp (-depth H L) ≤ (H⁻¹)^2 := by
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (down hh) 2)
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  linarith only [room hh hl,show 0 ≤ (order H L:ℝ)*(2*L) by positivity]

lemma exceptional : exp (-depth H L) < 1 :=
  exp_lt_one_iff.mpr (by linarith only [(broad hh hl).1])

end DC
end FourTerm
