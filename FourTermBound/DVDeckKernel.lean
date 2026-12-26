module

public import FourTermBound.DVDeckLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

namespace Cover
open MeasureTheory
open scoped ENNReal
variable {s : Finset (β → ℤ)} {w : α → ℤ}

variable {v : α → ℝ} {u t : β → ℝ} {F : (α → ℝ) → (β → ℝ) → ℝ≥0∞}

def pushed (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (F : (α → ℝ) → (β → ℝ) → ℝ≥0∞) (y : α → ℝ) :=
  (A.det.natAbs:ℝ≥0∞)⁻¹ * integral A B F y

def onLattice (L : AddSubgroup (α → ℤ)) (g : (α → ℝ) → ℝ≥0∞) (y : α → ℝ) :=
  ∑' z : ↥L, g (y+lift z.val)

lemma positive (hA : A.det ≠ 0) (hs : Representatives A B s) :
    0 < s.card ∧ 0 < (lattice A B).index := by
  have h := Int.natAbs_pos.mpr hA
  rw [← hs.cost] at h
  exact ⟨Nat.pos_of_ne_zero (by intro he; simp [he] at h),
    Nat.pos_of_ne_zero (by intro he; simp [he] at h)⟩

lemma index_factor (hA : A.det ≠ 0) (hs : Representatives A B s) :
    (s.card:ℝ≥0∞)⁻¹ = (lattice A B).index * (A.det.natAbs:ℝ≥0∞)⁻¹ := by
  have hc := (positive hA hs).1
  have hj : 0 < A.det.natAbs := Int.natAbs_pos.mpr hA
  have he : (s.card:ℝ≥0∞) * (lattice A B).index = A.det.natAbs := by exact_mod_cast hs.cost
  calc
    _ = (s.card:ℝ≥0∞)⁻¹ * (A.det.natAbs * (A.det.natAbs:ℝ≥0∞)⁻¹) := by
      rw [ENNReal.mul_inv_cancel (by exact_mod_cast hj.ne') (by simp),mul_one]
    _ = _ := by
      rw [← mul_assoc,← he,← mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast hc.ne')
        (by simp),one_mul]

theorem project (hA : A.det ≠ 0) (hs : Representatives A B s)
    (hF : Measurable (Function.uncurry F)) (v : α → ℝ) (t : β → ℝ) :
    (∫⁻ u, shift A B F v t u ∂law s) =
      (lattice A B).index * onLattice (lattice A B) (pushed A B F) (mapOut A B v t) := by
  rw [law_formula s (shift_meas _ _ hF v t)]
  change (s.card:ℝ≥0∞)⁻¹ * aggregate A B s F v t = _
  rw [tile hA hs hF,index_factor hA hs,onLattice]
  simp only [pushed,ENNReal.tsum_mul_left,mul_assoc]

theorem kernel_measure (hA : A.det ≠ 0) (B : Matrix α β ℤ) :
    ∃ ν : Measure (β → ℝ), IsProbabilityMeasure ν ∧
      ∀ F : (α → ℝ) → (β → ℝ) → ℝ≥0∞, Measurable (Function.uncurry F) →
      ∀ v t, (∫⁻ u, shift A B F v t u ∂ν) =
        (lattice A B).index * onLattice (lattice A B) (pushed A B F) (mapOut A B v t) := by
  obtain ⟨s,hs⟩ := shifts hA B
  exact ⟨law s,law_prob (positive hA hs).1,fun _ hF => project hA hs hF⟩

end Cover
end FiberSum
end FourTerm
