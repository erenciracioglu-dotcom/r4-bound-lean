module

public import FourTermBound.DVDBTorus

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

/-- The logarithm of the relative size of the small ball is at most
100 a p. We repeat the average sufficiently often to pay this loss. -/
def width (a w : ℝ) := (a^6*w^2)⁻¹
def passes (a p : ℝ) := ⌈1000*a*p⌉₊ + 2

lemma passes_upper (ha : 10^6 ≤ a) (hp : 1 ≤ p) :
    (passes a p:ℝ) ≤ 2000*a*p := by
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1000*a*p)
  unfold passes
  push_cast
  linarith only [h,mul_le_mul ha hp (by norm_num) (by linarith only [ha])]

lemma width_range (ha : 10^6 ≤ a) (hw : 2 ≤ w) :
    0 < width a w ∧ width a w ≤ 1 := by
  unfold width
  exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [ha])) (one_le_pow₀ (by linarith only [hw])))⟩

lemma width_loss (ha : 10^6 ≤ a) (hp : 1 ≤ p) (hw : 2 ≤ w)
    (hk : 0 ≤ K) (hk' : K ≤ w) (hw' : p ≤ w) (he : 1 ≤ a*ε) :
    (passes a p:ℝ)*(K*width a w) ≤ ε/100 := by
  have ha' : 0 < a := by linarith only [ha]
  have hu : 0 < w := by linarith only [hw]
  have hh : 200000*a^2 ≤ a^6 := by
    rw [show a^6 = a^2*a^4 by ring,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_trans (by linarith only [ha]) (le_self_pow₀
      (show 1 ≤ a by linarith only [ha]) (by decide : 4 ≠ 0))
  apply le_trans (mul_le_mul (passes_upper ha hp)
    (mul_le_mul_of_nonneg_right hk' (width_range ha hw).1.le)
    (mul_nonneg hk (width_range ha hw).1.le) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 2000*a))
    (mul_nonneg hu.le (width_range ha hw).1.le))
  rw [width,← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  apply le_of_mul_le_mul_left _ ha'
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg w),
    mul_le_mul_of_nonneg_right he (show 0 ≤ a^6*w^2 by positivity)]
end DB
end FourTerm
