module

public import FourTermBound.DVCXVariationPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {s ε X : ℝ}

variable {i : Fin a} {z u : ℝ}

lemma price_parts {n : ℕ} (hx : 100 ≤ X) (hm : (m:ℝ) ≤ X)
    (hv : (2:ℝ)^(n+n) ≤ exp (8*X)) (hu : 0 < u) (hu' : u ≤ 1) :
    m * (2*(1/u) + 2*(1/u)*2^(n+n)) + 1 ≤ fee X/u := by
  have he : (m:ℝ)+1 ≤ exp X := by linarith only [hm,add_one_le_exp X]
  have hd : (4:ℝ) ≤ exp X := by linarith only [hx,add_one_le_exp X]
  have h₁ : (1:ℝ) ≤ 2^(n+n) := one_le_pow₀ (by norm_num)
  have h₂ : 1 ≤ exp (X^2) := one_le_exp_iff.mpr (sq_nonneg _)
  have h₃ : 1 ≤ exp X := one_le_exp_iff.mpr (by linarith only [hx])
  rw [le_div_iff₀ hu,show (m * (2*(1/u) + 2*(1/u)*2^(n+n)) + 1)*u =
    m*(2+2*2^(n+n))+u by field_simp]
  apply le_trans _ (var_majorant hx)
  calc
    _ ≤ ((m:ℝ)+1) * 4 * 1 * 2^(n+n) * 1 := by
      nlinarith only [h₁,hu',mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m)]
    _ ≤ _ := by gcongr

lemma u_le (x : ℝ) : uScale x ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Even.pow_nonneg (by decide : Even 80) x)) (by norm_num))

end CX
end FourTerm
