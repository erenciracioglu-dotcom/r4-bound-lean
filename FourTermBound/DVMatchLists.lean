module

public import FourTermBound.DVMenuInstance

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

open Menu DQ

variable (Y : Finset (SiteMaps Z)) {H : ℝ}
  (z z' : Mark A)



variable {Q : Rule (Drawn A)}
/-- A common small family of middle readings, together with control
of the left variation in a neighborhood and of the right denominator.
The score and all labels are taken on the original sample. -/
def matching (Q : Rule (Drawn A)) :=
  ∀ (Z : Window A) (a : Pt I.n → ℝ), (∀ i ∈ I.sites, |a i| ≤ 1) →
    bothSigns I a → varies Z →
    DI.threshold (B p) ≤ Q.prob (winning Z a) →
      ∃ Y : Finset (SiteMaps Z), (Y.card:ℝ) ≤ exp (Menu.cost p w) ∧
        exp (-(finalBudget p w)) ≤ Q.prob (matched Y a)

lemma list_of_match (h : matching Q) : local_samples Q := by
  intro Z a ha hs hv hw
  obtain ⟨Y,hY,hp⟩ := h Z a ha hs hv hw
  exact ⟨_,small_menu a ha hY,hp.trans
    (Rule.prob_mono fun R _ hR => matched_adapted R a ha hR)⟩

lemma matching_lists (call : Call p C δ w t I f U) (h : matching Q) :
    SignedLists Q (finalBudget p w) :=
  adapted_lists call (list_of_match h)

def constantFamily (g : Vec Z.item.d × Vec Z.item.k) : Finset (SiteMaps Z) := {fun _ => g}

lemma constant_buffer (g : Vec Z.item.d × Vec Z.item.k) :
    Buffered (Menu.cost p w) Z (flatRight Z) (fixedFactors Z g) (constantFamily Z g) := by
  have h := (final_cost A.big w).large
  constructor
  · show ((1:ℕ):ℝ) ≤ exp (Menu.cost p w)
    exact_mod_cast (one_le_exp (show 0 ≤ Menu.cost p w by linarith only [h]))
  · intro z _
    simp only [leftAt,Factors.value,fixedFactors,eval_constant]
    constructor <;> intro i <;> simp [(exp_pos _).le]
  · intro z _
    rw [constantFamily,mem_singleton]
    funext i
    simp only [middleMap,fixedFactors,eval_constant]
  · intro z y _ _ _
    funext i
    simp only [middleMap,fixedFactors,eval_constant]
  intro z y _ _ _
  simp only [leftAt,Factors.value,fixedFactors,eval_constant,sub_self]
  constructor <;> intro i <;> simp [(exp_pos _).le]

end Segment
end DN
end FourTerm
