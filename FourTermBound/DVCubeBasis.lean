module

public import FourTermBound.DVCubeDual
public import FourTermBound.DVDet
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
namespace Cube
open Grid
variable {κ ι : Type} [Fintype κ] {d : ℕ} {W : Kernel d} {R : κ → κ → Pt d}
  {Z : Space W κ} {v : Option ι → κ → ℤ}
variable {j : ℕ} {u : Option (Fin j) → κ → ℤ} {o : κ} {p : Fin j → κ}
open Matrix

def pivot (u : Option (Fin j) → κ → ℤ) (p : Fin j → κ) : DK.Rows j :=
  Matrix.of fun i t => u (some i) (p t)

theorem exists_pivot (h : LinearIndependent ℝ (fun i : Fin j => fun t => (u (some i) t:ℝ))) :
    ∃ p : Fin j → κ, (pivot u p).det ≠ 0 := by
  let M := Matrix.of fun (i : Fin j) t => (u (some i) t:ℝ)
  obtain ⟨α,f,hi,hs,hl⟩ := exists_linearIndependent' ℝ M.col
  let inst : Fintype α := Fintype.ofInjective f hi
  have hr : M.rank = Fintype.card (Fin j) :=
    (show LinearIndependent ℝ M.row from h).rank_matrix
  have he : Fintype.card α = j := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hl,Set.finrank,hs,
      ← M.rank_eq_finrank_span_cols,hr,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq he).symm
  have hx : IsUnit (M.submatrix id (f ∘ e)).det := by
    rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit,
      Matrix.mulVec_injective_iff]
    exact hl.comp e e.injective
  let p := f ∘ e
  have hm : (Int.castRingHom ℝ).mapMatrix (pivot u p) = M.submatrix id (f ∘ e) := by
    ext i t
    rfl
  rw [← hm,← RingHom.map_det] at hx
  refine ⟨p,fun hh => hx.ne_zero ?_⟩
  rw [hh,map_zero]

variable [DecidableEq κ]

def rawDual (u : Option (Fin j) → κ → ℤ) (p : Fin j → κ) (i : Fin j) :=
  ∑ t, (pivot u p).adjugate t i • unitAt (p t)

def forms (o : κ) (u : Option (Fin j) → κ → ℤ) (p : Fin j → κ) :
    Option (Fin j) → κ → ℤ
  | none => (pivot u p).det • unitAt o
  | some i => rawDual u p i - coord (u none) (rawDual u p i) • unitAt o

lemma coord_raw (i l : Fin j) :
    coord (u (some l)) (rawDual u p i) = if i = l then (pivot u p).det else 0 := by
  have hm := congrArg (fun M : DK.Rows j => M l i) (Matrix.mul_adjugate (pivot u p))
  simp only [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,
    mul_zero,eq_comm (a:=l)] at hm
  simp only [rawDual,map_sum,map_zsmul,unit]
  simp only [zsmul_eq_mul,Int.cast_id]
  apply Eq.trans _ hm
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma forms_dual (ho : u none o = 1) (hi : ∀ i, u (some i) o = 0)
    (hn : (pivot u p).det ≠ 0) : Dual u (forms o u p) (pivot u p).det := by
  refine ⟨hn,?_⟩
  intro i l
  cases i <;> cases l <;>
    simp only [forms,map_sub,map_zsmul,unit,ho,hi,coord_raw] <;> simp

end Cube
end DM
end FourTerm
