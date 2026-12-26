module

public import FourTermBound.DVClosedPieces

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DN.Parts
variable {n q M : ℕ} {V : Progressions n}


variable {i : Fin n} {r : ℝ}

lemma round_index {n : ℕ} (hn : 0 < n) {t : ℝ} (hl : -(1/2:ℝ) ≤ t)
    (hu : t ≤ (n:ℝ) - 1/2) :
    ∃ j : ℤ, 0 ≤ j ∧ j < n ∧ |t - j| ≤ 1 := by
  by_cases ht : t < 0
  · exact ⟨0,le_refl _,by exact_mod_cast hn,by rw [Int.cast_zero,abs_le];constructor <;>
      linarith only [hl,ht]⟩
  refine ⟨⌊t⌋,Int.floor_nonneg.mpr (le_of_not_gt ht),Int.floor_lt.mpr ?_,?_⟩
  · rw [Int.cast_natCast];linarith only [hu]
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le t,Int.lt_floor_add_one t]

lemma cell_sample (h : Cell V i r) : ∃ z ∈ V.axis i, |r-z| ≤ V.step := by
  have hp : (0:ℝ) < V.step := by exact_mod_cast V.positive
  have hl : -(1/2:ℝ) ≤ (r-V.base i)/(V.step:ℝ) := by
    rw [le_div_iff₀ hp]; linarith only [h.1]
  have hu : (r-V.base i)/(V.step:ℝ) ≤ (V.len i:ℝ)-1/2 := by
    rw [div_le_iff₀ hp]; linarith only [h.2]
  obtain ⟨j,hj,ht,he⟩ := round_index (V.nonempty i) hl hu
  refine ⟨_,mem_image.mpr ⟨j,mem_Ico.mpr ⟨hj,ht⟩,rfl⟩,?_⟩
  have ha := mul_le_mul_of_nonneg_right he hp.le
  rw [← abs_of_pos hp,← abs_mul] at ha
  rw [abs_of_pos hp,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at ha
  push_cast
  rw [← sub_sub,mul_comm (V.step:ℝ)]
  exact ha
end DN.Parts
end FourTerm
