module

public import FourTermBound.DVLatticeStep
public import FourTermBound.DVDK
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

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


def equations : Endo d where
  toFun x j := rowValue (W.rows j) x
  map_add' x y := by
    funext j
    simp only [rowValue,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [rowValue,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_left_comm c]

lemma equations_eq : equations W x = 0 ↔ W.mem x := funext_iff

def toSup (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] V d :=
  (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv

def plane : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (equations W).ker.comap (toSup d).toLinearMap

def project : Endo d :=
  (toSup d).toLinearMap.comp ((plane W).starProjection.toLinearMap.comp
    (toSup d).symm.toLinearMap)

lemma project_at (x : V d) :
    project W x = toSup d ((plane W).starProjection ((toSup d).symm x)) := rfl

lemma inside (x : V d) : W.mem (project W x) :=
  (equations_eq W).mp ((plane W).starProjection_apply_mem ((toSup d).symm x))

lemma fix (hx : W.mem x) : project W x = x := by
  have h : (toSup d).symm x ∈ plane W := by
    change equations W (toSup d ((toSup d).symm x)) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact (equations_eq W).mpr hx
  rw [project_at,Submodule.starProjection_eq_self_iff.mpr h,LinearEquiv.apply_symm_apply]

lemma norm_toSup (y : EuclideanSpace ℝ (Fin d)) : ‖toSup d y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le y)

lemma norm_fromSup (x : V d) : ‖(toSup d).symm x‖ ≤ (d+1:ℝ) * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.norm_sq_eq]
  apply le_trans (b:=∑ _ : Fin d, ‖x‖^2)
  · exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) d]) (by positivity)

lemma project_bound (x : V d) : ‖project W x‖ ≤ (d+1:ℝ) * ‖x‖ :=
  (norm_toSup _).trans (((plane W).norm_starProjection_apply_le _).trans (norm_fromSup x))

def perp : Endo d := LinearMap.id - project W

lemma perp_def (x : V d) : perp W x = x - project W x := rfl

lemma perp_zero : perp W x = 0 ↔ W.mem x := by
  rw [perp_def,sub_eq_zero]
  exact ⟨fun h => h.symm ▸ inside W x,fun h => (fix W h).symm⟩

lemma perp_bound (x : V d) : ‖perp W x‖ ≤ (d+2:ℝ) * ‖x‖ := by
  rw [perp_def]
  apply (norm_sub_le _ _).trans
  linarith only [project_bound W x]

end Lattice
end DL
end FourTerm
