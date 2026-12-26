module

public import FourTermBound.DVPortionCount
public import FourTermBound.DVResidueSections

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

variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n) (r : Pt A.longs)

open DQ

abbrev Panel (A : Chart p w U) :=
  Pt A.small.n → Pt A.large.n → Pt A.longs → Insert A

def Periodic (G : Panel A) :=
  ∀ u v r t, Matches (cover p w) r t → G u v r = G u v t

def Regular (G : Panel A) := ∀ u v r, Valid (G u v r)

abbrev accepts :=
  Matches (cover p w) (R.raw.site r u v) x ∧
  Matches (cover p w) (R.raw.output r u v) (linear A.deck (LiftLaw.height A x))

def portion (G : Panel A) :=
  if Matches J.V.step r J.indices.base then
    if accepts R x u v r then J.read R h x (G u v r) else 0
  else 0

def labeled (G : Panel A) := price A x u v *
  (J.raw R).filterMean x (linear A.deck (LiftLaw.height A x)) u v
    (fun r => J.read R h x (G u v r))

def labelMean (G : Panel A) :=
  avg J.smallPart.support fun u => avg J.large.support fun v => J.labeled R h x u v G

def sees := u ∈ J.smallPart.support ∧ v ∈ J.large.support ∧ Matches J.V.step r J.indices.base

variable {G : Panel A}

lemma accept_iff {r t : Pt A.longs} (he : Matches (cover p w) r t) :
    accepts R x u v r ↔ accepts R x u v t :=
  and_congr ((R.raw.site_mod u v he).iff (Matches.same _ _))
    ((R.raw.output_mod u v he).iff (Matches.same _ _))

lemma labeled_eq (hg : Periodic G) :
    J.labeled R h x u v G = price A x u v *
      ((cover p w:ℝ)^(I.n+A.a) *
        ((J.V.step:ℝ)^A.longs * avg (cube A.longs (cover p w))
          (fun r => J.portion R h x u v r G))) := by
  let f := fun r => if accepts R x u v r then J.read R h x (G u v r) else 0
  have he : Cyclic (cover p w) f := by
    intro z z' hz
    simp only [f,accept_iff R x u v hz,hg u v z z' hz]
  exact congrArg (fun t => price A x u v * ((cover p w:ℝ)^(I.n+A.a) * t))
    ((J.raw R).across_cover (f:=f) he)

lemma one_labeled :
    J.labeled R h x u v (fun _ _ _ _ _ => 1) =
      price A x u v * (J.volumeAt R h x * J.modularMass R x u v) := by
  unfold labeled modularMass System.load System.filterMean
  simp only [one_read]
  congr 1
  rw [mul_left_comm (J.volumeAt _ _ _)]
  congr 1
  rw [← avg.mul]
  apply avg.congr
  intro r _
  split <;> simp

lemma one_mean :
    J.labelMean R h x (fun _ _ _ _ _ => 1) = J.volumeAt R h x * J.labelsAt R x := by
  unfold labelMean labelsAt
  simp_rw [one_labeled,mul_left_comm (price _ _ _ _) (J.volumeAt _ _ _),avg.mul]

end Segment
end DN
end FourTerm
