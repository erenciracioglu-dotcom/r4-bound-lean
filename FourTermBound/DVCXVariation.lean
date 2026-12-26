module

public import FourTermBound.DVCXDirection
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory
namespace CX
variable {f g : ℝ → ℝ} {a b C : ℝ}


lemma same_sign (hg : Continuous g) (hn : ∀ t ∈ Set.Ioo a b, g t ≠ 0) :
    (∀ t ∈ Set.Icc a b, 0 ≤ g t) ∨ (∀ t ∈ Set.Icc a b, g t ≤ 0) := by
  by_contra! h
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := h
  rcases le_total x y with hxy|hyx
  · obtain ⟨t,ht,he⟩ := intermediate_value_Ioo hxy hg.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (g x) (g y) from ⟨hx',hy'⟩)
    exact hn t ⟨hx.1.trans_lt ht.1,ht.2.trans_le hy.2⟩ he
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' hyx hg.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (g x) (g y) from ⟨hx',hy'⟩)
  exact hn t ⟨hy.1.trans_lt ht.1,ht.2.trans_le hx.2⟩ he

lemma sign_integral (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hc : ∀ t, |f t| ≤ C) (hab : a ≤ b) (hn : ∀ t ∈ Set.Ioo a b, g t ≠ 0) :
    (∫ x in a..b, |g x|) ≤ 2*C := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=f) (f':=g) (fun y _ => hf y) (hg.intervalIntegrable a b)
  rcases same_sign hg hn with hp|hp
  · have he : Set.EqOn (fun x => |g x|) g (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact fun x hx => abs_of_nonneg (hp x hx)
    rw [intervalIntegral.integral_congr he,hi]
    linarith only [abs_le.mp (hc b),abs_le.mp (hc a)]
  have he : Set.EqOn (fun x => |g x|) (fun x => -g x) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun x hx => abs_of_nonpos (hp x hx)
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_neg,hi]
  linarith only [abs_le.mp (hc b),abs_le.mp (hc a)]

end CX
end FourTerm
