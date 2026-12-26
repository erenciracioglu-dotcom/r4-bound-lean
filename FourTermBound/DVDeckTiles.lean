module

public import FourTermBound.DVDeckSolve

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

abbrev cube (β : Type) := cell (fun _ : β => 1) 0

omit [Fintype β] in
lemma tile_shift (u : β → ℝ) (x : β → ℤ) :
    u + lift x ∈ cell (fun _ : β => 1) x ↔ u ∈ cube β := by
  simp only [cube,cell,Set.mem_univ_pi,Set.mem_Ico,Pi.add_apply,lift,Pi.zero_apply,
    Int.cast_zero,div_one]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith only [h,h']

omit [Fintype β] in
lemma cover_all :
    (⋃ x : β → ℤ, cell (fun _ => 1) x) = Set.univ := by
  ext t
  exact iff_of_true (Set.mem_iUnion.mpr ⟨_,(in_cell (fun _ => one_pos)).mpr rfl⟩)
    (Set.mem_univ _)

omit [Fintype β] in
lemma disjoint : Pairwise (Function.onFun Disjoint (cell (fun _ : β => 1))) := by
  intro i j he
  apply Set.disjoint_left.mpr
  intro u hi hj
  exact he (((in_cell (fun _ => one_pos)).mp hi).symm.trans ((in_cell (fun _ => one_pos)).mp hj))

lemma translate (x : β → ℤ) (g : (β → ℝ) → ℝ≥0∞) :
    (∫⁻ u in cube β, g (u+lift x)) = ∫⁻ u in cell (fun _ => 1) x, g u := by
  rw [← lintegral_indicator (cell_meas _ _),← lintegral_indicator (cell_meas _ x),
    ← lintegral_add_right_eq_self ((cell (fun _ => 1) x).indicator g) (lift x)]
  apply lintegral_congr_ae
  filter_upwards with u
  simp only [Set.indicator,tile_shift]

theorem tiling (t : β → ℝ) (g : (β → ℝ) → ℝ≥0∞) :
    ∑' x : β → ℤ, (∫⁻ u in cube β, g (t+u+lift x)) = ∫⁻ u, g u := by
  have hh := lintegral_iUnion (fun i => cell_meas (fun _ : β => 1) i) disjoint
    (μ:=volume) (fun u => g (t+u))
  rw [cover_all,Measure.restrict_univ,lintegral_add_left_eq_self] at hh
  apply Eq.trans _ hh.symm
  apply tsum_congr
  intro x
  simp only [add_assoc]
  exact translate x (fun u => g (t+u))

lemma cube_volume : volume (cube β) = 1 := by
  rw [cube,cell_size (fun _ => one_pos)]
  simp

end Cover
end FiberSum
end FourTerm
