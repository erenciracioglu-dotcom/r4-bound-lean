module

public import FourTermBound.DVOneScore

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

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (R : Drawn A) (Z : Window A) (L : Right Z) (hg : R.Good)
  (h : RealSize p A.a) (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

lemma at_site (f : Pt I.n → ℝ) : Expected (cubeLaw 32)
    (fun e => avg (source Z).smallPart.support fun u =>
      avg (source Z).large.support fun v => oneValue R Z L hg h x u v f e)
    (base A x * (source Z).volumeAt R h x * f x * (source Z).labelsAt R x) := by
  rw [labelsAt,← avg.mul]
  apply Expected.mean
  intro u _
  rw [← avg.mul]
  apply Expected.mean
  intro v _
  exact one_expect R Z L hg h x u v f

/-- The scalar site weight evaluated at the input slice is exactly
the full DR score on original coordinates with the observable one. -/
theorem identity (f : Pt I.n → ℝ) :
    (R.model Z).score Z.intervals (R.modular Z L hg) A.big h f
      (fun _ _ _ _ _ _ _ => 1) =
      avg I.sites fun x => (source Z).weight R h x * f x := by
  let J := source Z
  have he := Expected.mean I.sites (fun x _ => at_site R Z L hg h x f)
  refine (congrArg (fun z => z / A.μ) he.value).trans ?_
  change avg I.sites (fun x => base A x * J.volumeAt R h x * f x * J.labelsAt R x) / A.μ = _
  rw [div_eq_mul_inv,← avg.mul_right]
  apply avg.congr
  intro x _
  unfold weight J
  ring

end Segment
end DN
end FourTerm
