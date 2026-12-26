module

public import FourTermBound.DVSeparate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
namespace Smoothing

lemma profile_nonneg {α : Type} {a k : ℕ} {D : Sample α a k} {S : Vec a}
    (hs : ∀ i, 0 < S i) (h : ∀ u ∈ D.sites, ∀ z, 0 ≤ D.φ u z)
    (x : Pt a) (Z : Vec k) : 0 ≤ profile D (massFactor S) x Z := by
  apply mul_nonneg (factor_pos hs).le
  apply avg.nonneg
  intro u hu
  split
  · exact h u hu _
  · exact le_rfl

lemma SeparatedScore.below {α : Type} {n d k a m : ℕ} {x v g : ℝ} {J : Box}
    {f : Pt J.n → ℝ} {P : Fin d → Quad J.n} {Z : Fin k → Quad J.n} {Y : Pt J.n → Vec n}
    {W : Vec n → Vec d → ℝ} {D : Fin k → Vec d} {H : Fin a → Pt d} {S : Vec a}
    {B : Sample α a k} {t : Pt d}
    (h : SeparatedScore J f g P Z Y W D H S B m t x v)
    (hf : ∀ i ∈ J.sites, f i ≤ 1)
    (hs : ∀ i, 0 < S i) (hw : MaskBounds W (earlyLip x))
    (hφ : ∀ u ∈ B.sites, ∀ z, 0 ≤ B.φ u z) : g < 1 := by
  by_contra! hg
  apply not_le_of_gt h
  apply sum_nonpos
  intro i hi
  unfold separatedTerm before
  split
  · apply sub_nonpos.mpr
    split
    · apply le_trans _ (show 0 ≤ reserve x from (exp_pos _).le)
      exact mul_nonpos_of_nonneg_of_nonpos (hw.cap _ _).1 (sub_nonpos.mpr
        ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((hf i hi).trans hg))
          (profile_nonneg hs hφ _ _)).trans (exp_pos _).le))
    · exact (exp_pos _).le
  · exact le_rfl

end Smoothing
end FourTerm
