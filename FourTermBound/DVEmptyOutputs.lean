module

public import FourTermBound.DVEmptyChart
public import FourTermBound.DVDOCheck

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I 0} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

namespace EmptyLift
open Cubes Cubes.Count LiftLaw MeasureTheory
variable (call : Call p C δ w t I f U) {j : ℕ}
lemma no_axis {α : Type} [Fintype α] (h : α → Fin 0) (v : α → ℝ) :
    ∏ i, v i = 1 :=
  prod_eq_one fun i _ => Fin.elim0 (h i)

lemma factor_one (Z : Table I.n j) (L : Vec (atlas call).a) :
    assembled (atlas call) Z L = 1 := by
  rw [factors_eq,no_axis Prod.snd,no_axis (fun i : Fin (atlas call).o => i),no_axis (fun i : Fin (atlas call).a => i),jacobianScale]
  change (1:ℝ)⁻¹ ^ Fintype.card (Pos j) * _ = _
  simp

lemma atoms_one (Z : Table I.n j) (y : ActualTable (atlas call) j) :
    outputAtoms (atlas call) (observed (atlas call) Z) y = 1 := by
  unfold outputAtoms Series.joinedOutputs Series.outputs
  have he {α : Type} [Fintype α] (h : α → Fin 0) (v : α → ℂ) :
      ∏ i, v i = 1 := prod_eq_one fun i _ => Fin.elim0 (h i)
  rw [he (fun i : Fin (atlas call).large.a => i),he (fun i : Fin (atlas call).small.a => i),one_mul]

theorem image (b : ℝ) : (law call).ImageLaw call b := by
  refine ⟨exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)),kinds call,labels p _,?_⟩
  intro j hj V _
  refine ⟨_,(law call).fixed_trivial _ hj b V,?_⟩
  intro x _ _ y _ u _
  dsimp only
  simp only [Kinds.exactFactor,factor_one,atoms_one,norm_one,one_mul]
  rfl

theorem comparison (hb : B p ≤ b) (hE : b^100 ≤ E p) : (law call).Comparison call b :=
  image_comparison call hb hE (duals call b) (image call b)

end EmptyLift
end DN
end FourTerm
