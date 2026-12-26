module

public import FourTermBound.DVDeckJacobian
public import FourTermBound.DVDeckTiles
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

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

def chunk (R : ℝ) : (γ → ℝ) → ℝ≥0∞ :=
  (Set.Icc (fun _ => -R) (fun _ => R)).indicator (fun _ => 1)

omit [Fintype γ] [DecidableEq γ] in
lemma chunk_one {x : γ → ℝ} (hx : ∀ i, |x i| ≤ R) : chunk R x = 1 :=
  Set.indicator_of_mem (Set.mem_Icc.mpr
    ⟨fun i => (abs_le.mp (hx i)).1,fun i => (abs_le.mp (hx i)).2⟩) _

omit [DecidableEq γ] in
lemma chunk_meas (R : ℝ) : Measurable (chunk (γ:=γ) R) :=
  measurable_const.indicator measurableSet_Icc

omit [DecidableEq γ] in
lemma integral_chunk (hR : 0 ≤ R) :
    (∫⁻ z : γ → ℝ, chunk R z) = ENNReal.ofReal ((2*R)^Fintype.card γ) := by
  rw [chunk,lintegral_indicator measurableSet_Icc,setLIntegral_one,Real.volume_Icc_pi]
  simp only [sub_neg_eq_add,← two_mul,prod_const,card_univ]
  rw [ENNReal.ofReal_pow (by positivity : 0 ≤ 2*R)]

def serial (M : Matrix γ γ ℝ) (R : ℝ) (x u : γ → ℝ) :=
  ∑' h : γ → ℤ, chunk R (M.mulVec (u+lift h) + x)

omit [DecidableEq γ] in
lemma serial_meas (R : ℝ) (x : γ → ℝ) : Measurable (serial M R x) := by
  apply Measurable.tsum
  intro h
  exact (chunk_meas _).comp ((continuous_const.matrix_mulVec
    (continuous_id.add continuous_const)).add continuous_const).measurable

theorem integral_serial (hm : M.det ≠ 0) (hR : 0 ≤ R) (x : γ → ℝ) :
    (∫⁻ u in cube γ, serial M R x u) = ENNReal.ofReal (|M.det|⁻¹ * (2*R)^Fintype.card γ) := by
  let g : (γ → ℝ) → ℝ≥0∞ := fun v => chunk R (v+x)
  have hg : Measurable g := (chunk_meas _).comp (measurable_id.add measurable_const)
  have hj (h : γ → ℤ) : AEMeasurable (fun u => g (M.mulVec (u+lift h))) (volume.restrict (cube γ)) :=
    (hg.comp (continuous_const.matrix_mulVec (continuous_id.add continuous_const)).measurable).aemeasurable
  have ht := tiling 0 (fun v => g (M.mulVec v))
  simp only [zero_add] at ht
  unfold serial
  rw [lintegral_tsum hj,ht,Cover.change hm hg,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (abs_pos.mpr hm)]
  unfold g
  rw [lintegral_add_right_eq_self,integral_chunk hR]

end Packing
end DL
end FourTerm
