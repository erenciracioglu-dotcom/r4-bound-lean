module

public import FourTermBound.DVDeckTiles
public import FourTermBound.DVDeckJacobian
public import FourTermBound.DVCubeAvg

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL.Reindex
open Matrix MeasureTheory FiberSum FiberSum.Cover Grid Smoothing
open scoped ENNReal

variable {γ β : Type} {a q : ℕ} {ι : Type} (e : γ ⊕ β ≃ Fin a)

variable [Fintype γ] [Fintype β]

variable {D : β → ℝ} {M : Matrix γ γ ℝ}

theorem floor_cells (hd : ∀ i, 0 < D i) (g : (β → ℤ) → ℝ≥0∞) :
    (∫⁻ t, g (code D t)) = ENNReal.ofReal (∏ i, D i)⁻¹ * ∑' l, g l := by
  have hc : (⋃ l, cell D l) = Set.univ :=
    Set.eq_univ_of_forall fun t => Set.mem_iUnion.mpr ⟨_,(in_cell hd).mpr rfl⟩
  have hj : Pairwise (Function.onFun Disjoint (cell D)) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj => h (((in_cell hd).mp hi).symm.trans ((in_cell hd).mp hj))
  have he := lintegral_iUnion (cell_meas D) hj (μ:=volume) fun t => g (code D t)
  rw [hc,Measure.restrict_univ] at he
  rw [he,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro l
  calc
    _ = ∫⁻ _ in cell D l, g l := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (cell_meas D l)] with t ht
      rw [(in_cell hd).mp ht]
    _ = _ := by rw [setLIntegral_const,cell_size hd,mul_comm]

variable [DecidableEq γ]

theorem deck_cells (hm : M.det ≠ 0) (x : γ → ℝ)
    {g : (γ → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t in cube γ, ∑' h : γ → ℤ, g (M.mulVec (t + lift h) + x)) =
    (ENNReal.ofReal |M.det|)⁻¹ * ∫⁻ t, g t := by
  let f : (γ → ℝ) → ℝ≥0∞ := fun t => g (t+x)
  have hf : Measurable f := hg.comp (measurable_id.add measurable_const)
  have hj (h : γ → ℤ) : AEMeasurable (fun u => f (M.mulVec (u+lift h))) (volume.restrict (cube γ)) :=
    (hf.comp (continuous_const.matrix_mulVec (continuous_id.add continuous_const)).measurable).aemeasurable
  have ht := tiling 0 (fun v => f (M.mulVec v))
  simp only [zero_add] at ht
  rw [lintegral_tsum hj,ht,Cover.change hm hf]
  unfold f
  rw [lintegral_add_right_eq_self]

lemma exchange {α δ : Type} (s : Finset α) (g : α → δ → ℝ≥0∞) :
    (∑ i ∈ s, ∑' j, g i j) = ∑' j, ∑ i ∈ s, g i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi,tsum_add,ih]

open DQ in
lemma shift_sum (hq : 0 < q) {f : Pt a → ℝ≥0∞}
    (hf : ∀ x y, Matches q x y → f x = f y) (t : Pt a) :
    (∑ z ∈ DQ.cube a q, f (z+t)) = ∑ z ∈ DQ.cube a q, f z := by
  let φ (z : Pt a) := rems q (z+t)
  have hφ : Set.InjOn φ (DQ.cube a q) := by
    intro a ha b hb he
    exact cube_unique ha hb ((matches_iff q (a+t) (b+t) |>.mpr he).cancel)
  have he : (DQ.cube a q).image φ = DQ.cube a q :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ => rems_mem hq _)
      (card_image_of_injOn hφ).ge
  apply (sum_congr (s₁:=DQ.cube a q) (f:=fun z => f (z+t)) (g:=fun z => f (φ z))
    rfl (fun z _ => hf _ _ (match_rems _ _).symm)).trans
  rw [← sum_image hφ,he]

end DL.Reindex
end FourTerm
