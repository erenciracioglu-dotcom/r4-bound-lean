module

public import FourTermBound.DVModSystem
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DQ
namespace Random

variable {q n l a r m : ℕ}

abbrev Vec (q n : ℕ) := Fin n → ZMod q
abbrev Table (q n l : ℕ) := Fin n → Vec q l

def collapse (X : Table q n l) (u : Vec q n) : Vec q l :=
  fun j => ∑ i, u i * X i j

def deficient (X : Table q n l) : Prop :=
  ∃ u : Vec q n, u ≠ 0 ∧ collapse X u = 0

open Matrix

variable [Fact q.Prime]

lemma rows {X : Table q n l} (h : ¬ deficient X) :
    LinearIndependent (ZMod q) (Matrix.of X).row := by
  rw [← Matrix.vecMul_injective_iff]
  intro x y he
  by_contra hh
  apply h
  refine ⟨x-y,sub_ne_zero.mpr hh,?_⟩
  change (x-y) ᵥ* (Matrix.of X) = 0
  rw [Matrix.sub_vecMul,sub_eq_zero]
  exact he

lemma nonsingular {X : Table q n l} (h : ¬ deficient X) :
    ∃ c : Fin n → Fin l, ((Matrix.of X).submatrix id c).det ≠ 0 := by
  let M := Matrix.of X
  obtain ⟨κ,f,hi,hs,hl⟩ := exists_linearIndependent' (ZMod q) M.col
  let inst : Fintype κ := Fintype.ofInjective f hi
  have hr : M.rank = Fintype.card (Fin n) := (rows h).rank_matrix
  have he : Fintype.card κ = n := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hl,Set.finrank,hs,
      ← M.rank_eq_finrank_span_cols,hr,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq he).symm
  refine ⟨f ∘ e,?_⟩
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit,
    Matrix.mulVec_injective_iff]
  exact hl.comp e e.injective

lemma minor {X : Table q n l} (h : ¬ deficient X)
    (M : Matrix (Fin n) (Fin l) ℤ) (he : ∀ i j, (M i j : ZMod q) = X i j) :
    ∃ c : Fin n → Fin l, ¬ (q:ℤ) ∣ (M.submatrix id c).det := by
  obtain ⟨c,hc⟩ := nonsingular h
  refine ⟨c,fun hd => hc ?_⟩
  have hp := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have hm : (Int.castRingHom (ZMod q)).mapMatrix (M.submatrix id c) =
      (Matrix.of X).submatrix id c := by
    ext i j
    exact he i (c j)
  rw [← hm,← RingHom.map_det]
  exact hp

end Random
end DQ
end FourTerm
