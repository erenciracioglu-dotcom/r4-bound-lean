module

public import FourTermBound.DVMatchLists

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
def spreads (Z : Window A) :=
  ∃ g g', DI.threshold (B p)/4 < |Z.item.F.read g-Z.item.F.read g'|

variable (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1) (hs : ¬ spreads Z)

include ha hs in
lemma quiet_score (hw : winning Z a₁ R) :
    alignedScore R Z (flatRight Z) hw.1 (fixedFactors Z 0) a₁ := by
  obtain ⟨g,hg⟩ := hw.2
  have ht : DI.threshold (B p) ≤ avg Z.V.support
      (fun z => signedAt R Z (flatRight Z) hw.1 (fixedFactors Z 0) a₁ z +
        DI.threshold (B p)/4) := by
    apply hg.trans
    apply avg.mono
    intro z hz
    have hx := ha _ (R.R.into (Z.fits.subset hz))
    have hm : |Z.item.F.read (g.X z,g.Z z) - Z.item.F.read 0| ≤ DI.threshold (B p)/4 :=
      le_of_not_gt fun h => hs ⟨_,_,h⟩
    have he : |a₁ (R.R.site z) * (Z.item.F.read (g.X z,g.Z z) - Z.item.F.read 0)| ≤
        DI.threshold (B p)/4 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hm
    rw [signedAt,valueAt,fixed_value]
    change a₁ (R.R.site z)*Z.item.F.read (g.X z,g.Z z) ≤ _
    linarith only [(abs_le.mp he).2]
  rw [avg.add,avg.const Z.V.present] at ht
  unfold alignedScore
  linarith only [ht]

include ha hs in
lemma quiet_matched (hw : winning Z a₁ R) : matched (constantFamily Z 0) a₁ R :=
  ⟨hw,hw.1,flatRight Z,fixedFactors Z 0,constant_buffer Z 0,quiet_score R Z a₁ ha hs hw⟩

def alignment (Q : Rule (Drawn A)) :=
  ∀ (Z : Window A) (a : Pt I.n → ℝ), (∀ i ∈ I.sites, |a i| ≤ 1) →
    bothSigns I a → spreads Z →
    DI.threshold (B p) ≤ Q.prob (winning Z a) →
      ∃ Y : Finset (SiteMaps Z), (Y.card:ℝ) ≤ exp (Menu.cost p w) ∧
        exp (-(finalBudget p w)) ≤ Q.prob (matched Y a)

lemma alignment.matching (h : alignment Q) : matching Q := by
  intro Z a ha hs _ hw
  by_cases hz : spreads Z
  · exact h Z a ha hs hz hw
  have hb := ((pow_le_pow_right₀ (show 1 ≤ B p by linarith only [A.big])
      (by decide : 5 ≤ 6)).trans (final_large A.big w).2)
  refine ⟨constantFamily Z 0,?_,(exp_monotone (neg_le_neg hb)).trans
    (hw.trans (Rule.prob_mono (fun R _ hh => quiet_matched R Z a ha hz hh)))⟩
  rw [constantFamily,card_singleton,Nat.cast_one]
  exact one_le_exp (by linarith only [(final_cost A.big w).large])

end Segment
end DN
end FourTerm
