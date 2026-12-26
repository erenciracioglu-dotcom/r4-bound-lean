module

public import FourTermBound.DVCXWeight
public import FourTermBound.DVCXDirection
public import FourTermBound.DVCXFee

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {s ε X : ℝ}


/-- The two bounds needed in the directional calculation. The weight
may depend on the smooth test, but is fixed throughout the translation. -/
def WeightFor (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin a) (F : Trial a b) (X : ℝ) :=
  ∃ w : Vec m → ℝ, Continuous w ∧ (∀ x, w x ≤ 1) ∧
    (∫ x, 1-w x ∂cubeLaw m) ≤ fee X * uScale X ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |∫ x, w x * inDirection P Q i F t x ∂cubeLaw m| ≤ fee X / uScale X

def Weighted : Prop :=
  ∀ (X : ℝ), 100 ≤ X → ∀ (a b m : ℕ), 0 < a → (a:ℝ)+b ≤ X → (m:ℝ) ≤ X →
    ∀ (P : Fin a → Form m) (Q : Fin b → Form m),
      Strong P Q (exp (X^2)) → ∀ i F, ContDiff ℝ 1 F → (∀ y, |F y| ≤ 1) →
        WeightFor P Q i F X

lemma path_at_cont (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin a) (t : ℝ) :
    Continuous (path P Q i t) := by
  unfold path
  exact (continuous_const.add (values_smooth P).continuous).prodMk (values_smooth Q).continuous

lemma mvt_total {r : ℝ} (hr : |r| ≤ exp (-(X^80))) :
    fee X/uScale X * |r| + 2*(fee X*uScale X) ≤ lossAxis X := by
  unfold lossAxis
  linarith only [move_price X hr]

lemma price_small {r : ℝ} (hr : |r| ≤ exp (-(X^80))) : |r| ≤ 1 :=
  hr.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Even.pow_nonneg (by decide : Even 80) X)))

lemma weight_mvt {i : Fin a} {F : Trial a b} (hf : ContDiff ℝ 1 F) (hc : ∀ y, |F y| ≤ 1)
    (h : WeightFor P Q i F X) {r : ℝ} (hr : |r| ≤ exp (-(X^80))) :
    (∫ z, F (path P Q i 0 z) ∂cubeLaw m) -
      (∫ z, F (path P Q i r z) ∂cubeLaw m) ≤ lossAxis X := by
  obtain ⟨w,hw,hw',hb,hl⟩ := h
  have hr' := price_small hr
  have h₁ := move_cutoff (f:=fun t x => F (path P Q i t x)) (g:=inDirection P Q i F)
    hw hw' (fun _ _ => hc _) (fun t => hf.continuous.comp (path_at_cont P Q i t))
    (direction_continuous (P:=P) (Q:=Q) hf i) (direction_deriv (P:=P) (Q:=Q) hf i) hl hb hr'
  exact h₁.trans (mvt_total hr)

lemma Weighted.axes (h : Weighted) (hx : 100 ≤ X)
    (ha : 0 < a) (hd : (a:ℝ)+b ≤ X) (hm : (m:ℝ) ≤ X)
    (hg : Strong P Q (exp (X^2))) : AxisBound P Q (exp (-(X^80))) (lossAxis X) := by
  intro i r hr F hf hc
  have ht := weight_mvt hf hc (h _ hx _ _ _ ha hd hm P Q hg i F hf hc) hr
  simpa only [path,zero_smul,zero_add,evaluate] using ht

theorem Weighted.translation (h : Weighted) : Translation := by
  intro x hx a b m ha hd hm P Q hg v hv F hf
  exact ((h.axes hx ha hd hm hg).borel v hv F hf).trans
    (axis_price hx (by linarith only [hd,Nat.cast_nonneg (α:=ℝ) b]))

end CX
end FourTerm
