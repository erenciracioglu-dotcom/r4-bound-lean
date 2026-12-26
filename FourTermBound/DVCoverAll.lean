module

public import FourTermBound.DVPackingPrice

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

variable {K}

omit [DecidableEq γ] [Fintype χ] in
lemma Bounds.expand (h : Bounds K σ v R) (hv : v ≤ 1) : Bounds K σ 1 (R/v) := by
  refine ⟨one_pos,(one_le_div h.pos).mpr (hv.trans h.large),h.scales,?_,h.normal,?_⟩
  · intro z hz i
    have he : ∀ k, |(v • z) k| ≤ 2*v := by
      intro k
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos h.pos,mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [hz k]) h.pos.le
    have hh := h.along _ he i
    rw [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos h.pos,mul_comm] at hh
    exact (le_div_iff₀ h.pos).mpr hh
  intro i
  rw [mul_one,div_mul_eq_mul_div]
  exact (le_div_iff₀ h.pos).mpr (h.sizes i)

omit [DecidableEq γ] in
lemma entire (h : Bounds K σ 1 R) (u : γ → ℝ) : 1 ≤ coverCost K σ R 0 u := by
  let z := 0 + S.embed (M.mulVec u)
  refine covers_one h (by intro i; simp [rowValue]) u (integers z) ?_
  intro k
  change |z k - (nearest (z k):ℝ)| ≤ 2*1
  rw [nearest,abs_le]
  constructor <;> linarith only [Int.floor_le (z k+1/2),Int.lt_floor_add_one (z k+1/2)]

theorem cover_lower (h : Bounds K σ v R) (hv : v ≤ 1) (hm : M.det ≠ 0) :
    1 ≤ volumeFactor M σ * (11*(R/v))^(Fintype.card γ+Fintype.card χ) := by
  have he := h.expand hv
  have ht := zero_le_one.trans he.large
  have hi := lintegral_mono (μ:=volume.restrict (cube γ)) (entire he)
  rw [setLIntegral_const,cube_volume,mul_one,cost_value K hm ht,← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by unfold price; positivity)] at hi
  exact hi.trans (price_le h.scales he.large)

end Packing
end DL
end FourTerm
