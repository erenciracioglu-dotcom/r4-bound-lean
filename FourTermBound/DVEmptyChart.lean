module

public import FourTermBound.DVChannelTransfer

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

def sheets (U : Fiber I 0) (p : ℕ) (w : ℝ) : Sheets p w U 0 where
  a := 0
  n := 0
  R := ⟨Equiv.equivOfIsEmpty _ _,0⟩
  N := 0
  H := 0
  e := 0
  size i := Fin.elim0 i
  limit i := Fin.elim0 i
  origin := rfl
  coord _ _ _ i := Fin.elim0 i
  lip i := Fin.elim0 i

def atlas (call : Call p C δ w t I f U) : Chart p w U where
  big := call.forecast.large
  b := 0
  center := by intro i; simp [rowValue]
  μ := 1
  large := sheets U p w
  small := sheets U p w
  above i := Fin.elim0 i
  below i := Fin.elim0 i
  a := 0
  o := 0
  dims := rfl
  row := 0
  deck := 0
  O := 0
  e := 0
  N := 0
  norm i := Fin.elim0 i
  omitted i := Fin.elim0 i
  loc _ _ _ i := Fin.elim0 i
  lip i := Fin.elim0 i
  col := 0
  bounded i := Fin.elim0 i
  inverse i := Fin.elim0 i
  lifts i := Fin.elim0 i
  mass := exp_le_one_iff.mpr (by linarith only [call.high_P])
  upper := by
    rw [one_mul]
    apply le_trans (b:=1) _ (one_le_exp (pow_nonneg
      (by linarith only [call.forecast.large] : 0 ≤ B p) 5))
    apply avg.bound ⟨_,I.origin⟩
    intro i _
    unfold indicator
    split <;> norm_num

def labels (p : ℕ) (l : ℕ) : Products p 0 l where
  row i := Fin.elim0 i
  col i := Fin.elim0 i
  rows i := Fin.elim0 i
  cols i := Fin.elim0 i
  disjoint i := Fin.elim0 i
  c := 0
  coeff := 0
  small i := Fin.elim0 i
  bump i := Fin.elim0 i

def law (call : Call p C δ w t I f U) : LiftLaw (atlas call) where
  density _ := 1
  regular := by
    constructor
    · exact fun _ => ⟨zero_le_one,one_le_exp (by positivity)⟩
    intro _ _ r hr _
    rw [sub_self,abs_zero]
    positivity
  total := ⟨Measure.dirac 0,inferInstance,fun _ => ⟨integrable_dirac (by simp),by simp⟩⟩
  chart _ _ _ _ i := Fin.elim0 i
  localize _ _ _ _ i := Fin.elim0 i
  retain _ _ := labels p _

def kinds (call : Call p C δ w t I f U) : Kinds (atlas call) where
  kind _ := none
  size i := Fin.elim0 i
  coordinate i := Fin.elim0 i

lemma duals (b : ℝ) : DualBounds (atlas call) b := by
  constructor <;> rintro (i|i) <;> exact Fin.elim0 i

end EmptyLift
end DN
end FourTerm
