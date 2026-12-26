module

public import FourTermBound.DVScalarForecast
public import FourTermBound.DVDMActive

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

lemma active_eq : Z.setup.active x ↔ here A x := by
  rw [Setup.active,Setup.chart_eq]
  rfl

lemma real_eq : Z.outputs.real x = mat A.row (normalizedError A x) := by
  rw [Outputs.real,Setup.local_eq]
  rfl

lemma beta_eq : Z.setup.beta x = LiftLaw.height A x := by
  rw [Setup.beta,Setup.chart_eq]
  rfl

lemma base_eq : Z.outputs.site f x = base A x * f x := by
  rw [Outputs.site,base,active_eq,Outputs.omitted,beta_eq,Setup.local_eq]
  rw [ite_mul,zero_mul]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

lemma price_eq : Z.setup.weight x u v 1 = price A x u v := by
  let H (z : Pt d) := massFactor (DJ.squares A.small.N) *
    (if A.small.R.products u = linear A.small.H z then
      massFactor (DJ.squares A.large.N) *
        (if A.large.R.products v = linear A.large.H z then (1:ℝ) else 0)
      else 0)
  exact congrArg H (beta_eq Z x)

lemma constant_label (c : ℝ) :
    (R.modular Z L hg).D.filterMean x (Z.outputs.deck x) u v (fun _ => c) =
      (source Z).modularMass R x u v * c := by
  let D := (source Z).raw R
  let b := linear A.deck (LiftLaw.height A x)
  have hb : Z.outputs.deck x = b := congrArg (linear A.deck) (beta_eq Z x)
  have hi : D.filterMean x b u v (fun _ => c) = D.load x b u v * c := by
    rw [DQ.System.load,DQ.System.filterMean,DQ.System.filterMean,mul_assoc,← avg.mul_right]
    congr 1
    apply avg.congr
    intro r _
    split <;> simp
  exact (congrArg (fun z => D.filterMean x z u v (fun _ => c)) hb).trans hi

lemma one_probe (e : Vec 32) (r : Pt (R.modular Z L hg).D.m) :
    (R.model Z).probe Z.intervals (R.modular Z L hg) A.big h
      (fun _ _ _ _ _ _ _ => 1) e x u v r =
      ((source Z).plane R).jac * ((source Z).plane R).inside (normalized I x) e *
      (source Z).realMass R h x := by
  simp only [Model.probe,Plane.inside,real_eq,mul_assoc,ite_mul,one_mul,zero_mul]
  rfl

end Segment
end DN
end FourTerm
