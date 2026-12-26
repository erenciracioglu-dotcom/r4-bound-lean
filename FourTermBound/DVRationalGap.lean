module

public import FourTermBound.DVEuclideanKernel
public import FourTermBound.DVProjectedBasis

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
namespace Lattice
open Module
variable {d n : ℕ} {P : Endo d} {x : V d} {h : Pt d}

variable (W : Kernel d)


lemma point_gap (h : Pt d) (he : point h ≠ 0) : 1 ≤ ‖point h‖ := by
  have hm : ∃ i, h i ≠ 0 := by
    by_contra! hh
    exact he (by ext i; simp [point,hh])
  obtain ⟨i,hi⟩ := hm
  apply le_trans _ (abs_coord _ i)
  unfold point
  exact_mod_cast Int.one_le_abs hi

lemma integral_gap (hi : ∀ h : Pt d, ∃ z : Pt d, P (point h) = point z) : Gap P := by
  refine ⟨1,zero_lt_one,fun h hh => ?_⟩
  obtain ⟨z,he⟩ := hi h
  rw [he] at hh ⊢
  exact point_gap _ hh

lemma equations_gap : Gap (equations W) := by
  apply integral_gap
  intro h
  refine ⟨fun j => ∑ i, W.rows j i * h i,?_⟩
  funext j
  change rowValue _ (point h) = _
  simp [rowValue,point]

theorem perp_gap : Gap (perp W) := by
  let C := LinearMap.toContinuousLinearMap (equations W)
  obtain ⟨s,hs,hb⟩ := equations_gap W
  have hc : 0 < ‖C‖+1 := by positivity
  refine ⟨s/(‖C‖+1),div_pos hs hc,fun h hh => ?_⟩
  have hf : equations W (point h) ≠ 0 := fun h0 =>
    hh ((perp_zero W).mpr ((equations_eq W).mp h0))
  have he : C (perp W (point h)) = equations W (point h) := by
    change equations W (perp W (point h)) = _
    rw [perp_def,map_sub,(equations_eq W).mpr (inside W _),sub_zero]
  rw [div_le_iff₀ hc,mul_comm]
  apply (hb _ hf).trans
  rw [← he]
  exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (by linarith only : ‖C‖ ≤ ‖C‖+1) (norm_nonneg _))

end Lattice
end DL
end FourTerm
