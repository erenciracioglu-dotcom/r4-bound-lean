module

public import FourTermBound.DVWholeSeparate
public import FourTermBound.DVRowDeck
public import FourTermBound.DVChannelReal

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
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}


variable (r : Fin A.a)

variable {Y : ℝ}

variable {γ : Type} [Fintype γ] [DecidableEq γ] {M : Matrix γ γ ℝ}

def axesInput (D : Products p A.a (DS.rest p A.a)) (loc : γ → Fin A.a) (i : γ) :=
  (allRow (A:=A) D (loc i)).realInput

def axesOutput (D : Products p A.a (DS.rest p A.a)) (hj : j ≤ 3)
    (x : LongTable A j) (y : ActualTable A j) (loc : γ → Fin A.a) (i : γ) :=
  realMass (loc i) D hj x y

include call in
theorem real_average (σ : Type) [Countable σ] (hM : M.det ≠ 0)
    (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (loc : γ → Fin A.a) :
    Whole.Averaged σ (quadratics (combine x y)) M
      (axesInput (A:=A) D loc) (axesOutput D hj x y loc) := by
  apply Whole.separated σ hM
  · exact fun i => (allRow (A:=A) D (loc i)).realInput_cont A.big
  · exact fun i => (allRow (A:=A) D (loc i)).realInput_compact A.big
  · exact fun i => (allRow (A:=A) D (loc i)).realInput_nn A.big
  intro i
  have hv := all_valid call (loc i) hb hE h hi
  exact ⟨slot hv.inj,nonsingular (hv.minor one_pos),hv.original⟩

end LiftLaw
end DN
end FourTerm
