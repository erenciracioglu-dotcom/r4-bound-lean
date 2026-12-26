module

public import FourTermBound.DVFiniteLines
public import FourTermBound.DVLeftMotion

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
variable (J : Segment A b) (R : Drawn A)

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

open Menu DQ

variable (Y : Finset (SiteMaps Z)) {H : ℝ}
  (z z' : Mark A)



open Stretch
namespace Mark



def actual (Z : Window A) (z : Mark A) := DS.Return.labels (S:=Z.setup) z.u z.v

def actualRegion (Z : Window A) := Stretch.join
  (onProduct (source Z).large) (onProduct (source Z).smallPart)

def rawMiddle (x : Vec A.actual) : SiteMaps Z := fun i =>
  G.middle.eval (Fin.append (asReal i) x)

variable {Z z z'} (hh : Budget (B p) H b)
  (hz : inside z (source Z)) (hz' : inside z' (source Z))
  (hn : Near q (pieces H) z z')

include hh hz hz' hn in
lemma actual_span : Span (actualRegion Z) (steps H) (actual Z z) (actual Z z') := by
  have hv : Span (onProduct (source Z).large) (steps H) (asReal z.v) (asReal z'.v) := by
    refine span_discrete hz.1.2.1 hz'.1.2.1 hh.extends_far ?_
    intro i
    refine (hh.scaled_motion (hn.2.1 i).2.1 (Nat.cast_nonneg _)).trans ?_
    rw [← A.sides_large i]
    exact Z.fits.length (Fin.natAdd A.longs (Fin.castAdd A.small.n i))
  have hu : Span (onProduct (source Z).smallPart) (steps H) (asReal z.u) (asReal z'.u) := by
    refine span_discrete hz.1.1 hz'.1.1 hh.extends_far ?_
    intro i
    refine (hh.scaled_motion (hn.2.2 i).2.1 (Nat.cast_nonneg _)).trans ?_
    rw [← A.sides_small i]
    exact Z.fits.length (Fin.natAdd A.longs (Fin.natAdd A.large.n i))
  exact hv.pairing hu

variable {Y G}

include hh in
lemma squares (hY : (Y.card:ℝ) ≤ exp H) : Y.card ^ 2 ≤ steps H := by
  have he : (Y.card:ℝ)^2 ≤ (steps H:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) hY 2).trans
    rw [sq,← exp_add]
    exact (exp_monotone (by linarith only [hh.large] : H+H ≤ 30*H)).trans (Nat.le_ceil _)
  exact_mod_cast he

include hh hz hz' hn in
lemma stable (hY : (Y.card:ℝ) ≤ exp H)
    (hc : ∀ z, inside z (source Z) → middleMap Z G z ∈ Y) :
    middleMap Z G z = middleMap Z G z' := by
  have hm : ∀ v, actualRegion Z v → rawMiddle Z G v ∈ Y := by
    rintro _ ⟨_,_,⟨v,hv,rfl⟩,⟨u,hu,rfl⟩,rfl⟩
    exact hc ⟨z.s,z.e,z.t,z.r,u,v⟩ ⟨⟨hu,hv,hz.1.2.2⟩,hz.2⟩
  have hf := (actual_span hh hz hz' hn).frozen (squares hh hY) hm
  funext i
  apply Prod.ext
  · funext j
    exact hf (fun f => (f i).1 j) (fun x y => with_fixed (asReal i) x y (G.middle.X j))
  funext j
  exact hf (fun f => (f i).2 j) (fun x y => with_fixed (asReal i) x y (G.middle.Z j))

end Mark

end Segment
end DN
end FourTerm
