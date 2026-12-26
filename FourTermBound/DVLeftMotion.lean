module

public import FourTermBound.DVLeftDomain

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


variable {Z z z'} (hh : Budget (B p) H b)
  (hz : inside z (source Z)) (hz' : inside z' (source Z))
  (hn : Near q (pieces H) z z')

include hh hz hz' hn
lemma joint_motion :
    Bridge (legalLeft Z) (steps H) (atLeft Z z) (atLeft Z z') := by
  obtain ⟨ht,he⟩ := real_motion hh hz hz' hn
  have hv : Bridge (onProduct (source Z).large) (steps H) (asReal z.v) (asReal z'.v) := by
    refine discrete_axis hz.1.2.1 hz'.1.2.1 hh.extends_far ?_
    intro i
    refine (hh.scaled_motion (hn.2.1 i).2.1 (Nat.cast_nonneg _)).trans ?_
    rw [← A.sides_large i]
    exact Z.fits.length (Fin.natAdd A.longs (Fin.castAdd A.small.n i))
  have hu : Bridge (onProduct (source Z).smallPart) (steps H) (asReal z.u) (asReal z'.u) := by
    refine discrete_axis hz.1.1 hz'.1.1 hh.extends_far ?_
    intro i
    refine (hh.scaled_motion (hn.2.2 i).2.1 (Nat.cast_nonneg _)).trans ?_
    rw [← A.sides_small i]
    exact Z.fits.length (Fin.natAdd A.longs (Fin.natAdd A.large.n i))
  exact ht.pairing (he.pairing (hv.pairing hu))

lemma one_coordinate (F : Form (rest p A.a + outside Z.setup))
    (hb : ∀ z : Mark A, inside z (source Z) → |F.eval (atLeft Z z)| ≤ exp H) :
    |F.eval (atLeft Z z') - F.eval (atLeft Z z)| ≤ exp (-(20*H)) := by
  refine hh.final_motion ((joint_motion hh hz hz' hn).variation F ?_ hh.extends_far)
  intro x hx
  obtain ⟨w,hw,rfl⟩ := left_witness Z hx
  exact hb w hw

lemma left_motion {G : Factors Z.outputs}
    (hb : ∀ z : Mark A, inside z (source Z) →
      Bounded (leftAt Z G z).1 (exp H) ∧ Bounded (leftAt Z G z).2 (exp H)) :
    Bounded ((leftAt Z G z').1-(leftAt Z G z).1) (exp (-(20*H))) ∧
    Bounded ((leftAt Z G z').2-(leftAt Z G z).2) (exp (-(20*H))) :=
  ⟨fun i => one_coordinate hh hz hz' hn (G.left.X i) (fun z h => (hb z h).1 i),
   fun i => one_coordinate hh hz hz' hn (G.left.Z i) (fun z h => (hb z h).2 i)⟩

end Mark

end Segment
end DN
end FourTerm
