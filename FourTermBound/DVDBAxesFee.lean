module

public import FourTermBound.DVDBWidth

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ ShiftRoth DC Grid
open scoped ComplexConjugate
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p v t ε : ℝ}
variable {A C U P Z : Finset G} {m n : ℕ}
variable {x y h : G}
variable {φ : Vec m → ℝ} {γ : G → Vec m} {χ : CharG G} {T f g : G → ℝ}

lemma log_low (hw : 2 ≤ w) : 1/2 ≤ log w := by
  have h := log_le_sub_one_of_pos (show 0 < w⁻¹ by positivity)
  rw [log_inv,← one_div] at h
  linarith only [h,one_div_le_one_div_of_le (by norm_num) hw]

omit [Fintype G] in
lemma width_fee (ha : 10^6 ≤ a) (hp : 1 ≤ p) (hw : 2 ≤ w)
    (hd : size Γ * log w ≤ p) :
    ((11/width a w)^2)^Γ.card ≤ exp (100*a*p) := by
  have h₁ := size_nonneg Γ
  have h₂ : size Γ ≤ 2*p := by
    linarith only [hd,mul_le_mul_of_nonneg_left (log_low hw) h₁]
  have h₃ : 0 < a := by linarith only [ha]
  have h₄ : 0 < w := by linarith only [hw]
  have hr := (width_range ha hw).1
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_pow,log_exp]
  change size Γ*((2:ℕ)*log (11/width a w)) ≤ _
  rw [width,div_inv_eq_mul,log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  have h₅ : log 11 + 6*log a ≤ 7*a := by
    linarith only [ha,log_le_sub_one_of_pos (show (0:ℝ) < 11 by norm_num),log_le_sub_one_of_pos h₃]
  linarith only [hd,mul_le_mul_of_nonneg_left h₅ h₁,mul_le_mul_of_nonneg_right h₂ h₃.le,
    mul_le_mul_of_nonneg_right ha (show 0 ≤ p by linarith only [hp]),hp]

lemma axes_fee (hc : AffineData γ) (ha : 10^6 ≤ a) (hp : 1 ≤ p) (hw : 2 ≤ w)
    (hd : (m:ℝ)*log w ≤ p) :
    size (univ : Finset G) ≤ exp (100*a*p)*size (ball (axes hc) (width a w)) := by
  obtain ⟨hr,hr'⟩ := width_range ha hw
  apply (ball_volume _ hr hr').trans
  have he := (mul_le_mul_of_nonneg_right (axes_size hc)
    (log_nonneg (by linarith only [hw] : 1 ≤ w))).trans hd
  exact mul_le_mul_of_nonneg_right (width_fee ha hp hw he) (size_nonneg _)

end DB
end FourTerm
