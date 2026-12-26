module

public import FourTermBound.DVSheetPacking

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open Matrix MeasureTheory FiberSum FiberSum.Cover
open scoped ENNReal

namespace Packing
variable {γ χ : Type} [Fintype γ] [DecidableEq γ] {M : Matrix γ γ ℝ} {R : ℝ}

open Grid Local Smoothing
variable {d : ℕ} {W : Kernel d} {S : RealAxes W γ} {v : ℝ}
  (K : Code S M χ) {σ : χ → ℝ}


variable [Fintype χ]

def volumeFactor (M : Matrix γ γ ℝ) (σ : χ → ℝ) := |M.det|⁻¹ * ∏ i, σ i

def price (M : Matrix γ γ ℝ) (σ : χ → ℝ) (R : ℝ) :=
  ((casesOf σ R).card:ℝ) * (|M.det|⁻¹ * (2*R)^Fintype.card γ)

omit [DecidableEq γ] in
lemma cost_meas (x : Vec d) : Measurable (coverCost K σ R x) :=
  Finset.measurable_fun_sum _ fun _ _ => serial_meas R _

lemma cost_value (hm : M.det ≠ 0) (hR : 0 ≤ R) (x : Vec d) :
    (∫⁻ u in cube γ, coverCost K σ R x u) = ENNReal.ofReal (price M σ R) := by
  unfold coverCost price
  rw [lintegral_finsetSum _ (f:=fun z => serial M R (S.coords x + K.drift (lift z)))
    (fun _ _ => serial_meas _ _)]
  simp_rw [integral_serial hm hR]
  rw [sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

lemma price_le (hs : ∀ i, 1 ≤ σ i) (hr : 1 ≤ R) :
    price M σ R ≤ volumeFactor M σ * (11*R)^(Fintype.card γ+Fintype.card χ) := by
  have h := count_box (D:=fun i => R * σ i) (fun i => one_le_mul_of_one_le_of_one_le hr (hs i))
  rw [prod_mul_distrib,prod_const,card_univ] at h
  have hr' := zero_le_one.trans hr
  have hz : 0 ≤ (casesOf σ R).card * |M.det|⁻¹ := by positivity
  rw [price,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ 2*R)
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 11) hr') _) hz).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ |M.det|⁻¹)) (by positivity)).trans
  rw [volumeFactor,pow_add,mul_pow]
  exact le_of_eq (by ring)

end Packing
end DL
end FourTerm
