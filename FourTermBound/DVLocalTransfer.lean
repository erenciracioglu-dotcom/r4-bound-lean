module

public import FourTermBound.DVMenuParts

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

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

open Menu
variable (call : Call p C δ w t I f U)
  (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1) (hs : alignedScore R Z L hg G a₁)
  (hw : winning Z a₁ R) (hl : G.limited Z.intervals)

/-- A menu with pointwise accuracy in a neighborhood of every input
sample. The only score in this premise is computed on the sample. -/
def local_samples (Q : Rule (Drawn A)) :=
  ∀ (Z : Window A) (a : Pt I.n → ℝ), (∀ i ∈ I.sites, |a i| ≤ 1) →
    bothSigns I a → varies Z →
    DI.threshold (B p) ≤ Q.prob (winning Z a) →
      ∃ N, ListOK (finalBudget p w) N ∧
        exp (-(finalBudget p w)) ≤ Q.prob (adapted N Z a)

include call in
lemma adapted_lists {Q : Rule (Drawn A)} (h : local_samples Q) :
    SignedLists Q (finalBudget p w) := by
  intro Z a ha hs hv hw
  obtain ⟨N,hN,hp⟩ := h Z a ha hs hv hw
  exact ⟨N,hN,hp.trans (Rule.prob_mono
    (fun R _ hh => adapted_prepared R Z a N call ha hh))⟩

end Segment
end DN

end FourTerm
