module

public import FourTermBound.DVFlatten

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
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

variable (Z : Window A) (L : Right Z) (hg : R.Good) (x : Pt I.n)
    (u : Pt A.small.n) (v : Pt A.large.n) (r : Pt A.longs)
    (F : Reading (R.modular Z L hg))


lemma at_input (f : Pt I.n → ℝ) (ht : Regular (flatten R Z L hg F x)) :
    Expected (cubeLaw 32)
      (fun e => avg (source Z).smallPart.support fun u =>
        avg (source Z).large.support fun v => DT.observe (R.modular Z L hg) f
          ((R.model Z).probe Z.intervals (R.modular Z L hg) A.big h F e) x u v)
      (base A x * f x * (source Z).labelMean R h x (flatten R Z L hg F x)) := by
  rw [labelMean,← avg.mul]
  apply Expected.mean
  intro u _
  rw [← avg.mul]
  apply Expected.mean
  intro v _
  exact averaged_entry R h Z L hg x u v F f ht

theorem original_score (a : Pt I.n → ℝ) (ht : ∀ x ∈ I.sites, Regular (flatten R Z L hg F x)) :
    (R.model Z).score Z.intervals (R.modular Z L hg) A.big h a F =
      (source Z).readMean R h a (flatten R Z L hg F) := by
  have he := Expected.mean I.sites fun x hx => at_input R h Z L hg x F a (ht x hx)
  refine (congrArg (fun z => z / A.μ) he.value).trans ?_
  unfold readMean
  simp only [div_eq_mul_inv,avg.mul_right]

end Segment
end DN
end FourTerm
