module

public import FourTermBound.DVDeckTiles

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Cover
open MeasureTheory
open scoped ENNReal
variable {γ : Type}

lemma tiling_origin (v : γ → ℝ) (x : γ → ℤ) :
    v + lift x ∈ cube γ ↔ v ∈ cell (fun _ => 1) (-x) := by
  rw [← tile_shift (v+lift x) (-x),show lift (-x) = -lift x by
    funext i; simp [lift],add_neg_cancel_right]

lemma periodized_indicator {f : (γ → ℝ) → ℝ≥0∞}
    (hp : ∀ u k, f (u+lift k) = f u) (v : γ → ℝ) :
    ∑' x, (cube γ).indicator f (v + lift x) = f v := by
  have hh : v ∈ ⋃ x : γ → ℤ, cell (fun _ => 1) x := by rw [cover_all]; trivial
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hh
  rw [tsum_eq_single (-x)]
  · rw [Set.indicator_of_mem ((tiling_origin _ _).mpr (by rwa [neg_neg])),hp]
  intro y hy
  apply Set.indicator_of_notMem
  rw [tiling_origin]
  intro h
  apply hy
  apply neg_injective
  rw [neg_neg]
  exact Classical.byContradiction fun hn => Set.disjoint_left.mp (disjoint hn) h hx

variable [Fintype γ]

theorem periodic_integral {f : (γ → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ u k, f (u+lift k) = f u) (t : γ → ℝ) :
    (∫⁻ u in cube γ, f (t+u)) = ∫⁻ u in cube γ, f u := by
  have hm := hf.indicator (cell_meas (fun _ : γ => 1) 0)
  have hj (x : γ → ℤ) : AEMeasurable
      (fun u => (cube γ).indicator f (t+u+lift x)) (volume.restrict (cube γ)) :=
    (hm.comp ((measurable_const.add measurable_id).add measurable_const)).aemeasurable
  conv_lhs => enter [2,u]; rw [← periodized_indicator hp (t+u)]
  rw [lintegral_tsum hj,tiling t ((cube γ).indicator f),lintegral_indicator (cell_meas _ _)]

end FiberSum.Cover
end FourTerm
