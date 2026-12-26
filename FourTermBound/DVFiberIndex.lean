module

public import FourTermBound.DVCubeLattice
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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

def pivot (A : Matrix α α ℤ) := (LinearMap.range (Matrix.toLin' A)).toAddSubgroup

lemma mem_pivot {y : α → ℤ} : y ∈ pivot A ↔ ∃ v, A.mulVec v = y := Iff.rfl

lemma cancel (hA : A.det ≠ 0) : Function.Injective A.mulVec := by
  intro x y he
  have ht := congrArg A.adjugate.mulVec he
  simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at ht
  funext i
  have hh := congrFun ht i
  simp only [Pi.smul_apply,smul_eq_mul] at hh
  exact mul_left_cancel₀ hA hh

lemma pivot_index (hA : A.det ≠ 0) : (pivot A).index = A.det.natAbs := by
  let f : (α → ℤ) →ₗ[ℤ] (α → ℤ) := Matrix.toLin' A
  let e := LinearEquiv.ofInjective f (cancel hA)
  have he := Submodule.natAbs_det_equiv (LinearMap.range f) e
  change (LinearMap.det f).natAbs = (pivot A).index at he
  rw [← LinearMap.det_toMatrix',show LinearMap.toMatrix' f = A by simp [f]] at he
  exact he.symm

abbrev Residues (A : Matrix α α ℤ) := (α → ℤ) ⧸ pivot A

def proj (A : Matrix α α ℤ) := QuotientAddGroup.mk' (pivot A)

def image (A : Matrix α α ℤ) (B : Matrix α β ℤ) : (β → ℤ) →+ Residues A :=
  (proj A).comp B.mulVecLin.toAddMonoidHom

def lattice (A : Matrix α α ℤ) (B : Matrix α β ℤ) :=
  (image A B).range.comap (proj A)

lemma allowed : image A B x = proj A z ↔ ∃ v, A.mulVec v + B.mulVec x = z := by
  rw [← sub_eq_zero,show image A B x = proj A (B.mulVec x) by rfl,← map_sub]
  change (↑(B.mulVec x-z) : Residues A) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff,← AddSubgroup.neg_mem_iff,neg_sub,mem_pivot]
  exact exists_congr fun v => eq_sub_iff_add_eq

lemma mem_lattice : z ∈ lattice A B ↔ ∃ x v, A.mulVec v + B.mulVec x = z := by
  rw [lattice,AddSubgroup.mem_comap,AddMonoidHom.mem_range]
  exact exists_congr fun _ => allowed

lemma fraction (hA : A.det ≠ 0) (B : Matrix α β ℤ) :
    Nat.card (image A B).range * (lattice A B).index = A.det.natAbs := by
  rw [lattice,proj,AddSubgroup.index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective _),
    AddSubgroup.card_mul_index,← pivot_index hA]
  rfl

end FiberSum
end FourTerm
