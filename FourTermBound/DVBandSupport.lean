module

public import FourTermBound.DVBandDensity
public import FourTermBound.DVChartWidth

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

namespace Products
variable (D : Products p a l) (J : Band b l)

variable (h : RealSize p a) (hb : B p ≤ b)


open LiftLaw

include h in
lemma band_range {x : Vec l} (hx : UnitBox x) (i : Fin a) :
    |D.out (J.param x) i| ≤ axisCost p := by
  apply (abs_add_le _ _).trans
  apply (add_le_add (D.small i) (abs_sum_le_sum_abs _ _)).trans
  apply le_trans (b:=exp (-B p) + ∑ _ : Fin (realPairs p), 2*exp (-B p)*2*2)
  · apply add_le_add le_rfl
    apply sum_le_sum
    intro j _
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (D.size i j).2 (J.range hx _) (abs_nonneg _) (by positivity))
      (J.range hx _) (abs_nonneg _) (by positivity)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,axisCost]
  have he := real_pairs_B h.large
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity)))
  rw [show exp (-B p)+ B p*(2*exp (-B p)*2*2) = (1+8*B p)*exp (-B p) by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [h.large]) (exp_pos _).le

lemma band_inside (z : Vec a) : ∀ᵐ x ∂D.measureAt J h hb z, UnitBox x := by
  let := D.is_finite J h hb z
  let W := D.band_version J h hb
  let S := {x : Vec l | ¬ UnitBox x}
  have hs : MeasurableSet S := by simp only [S,DR.in_box]; exact measurableSet_Icc.compl
  let g := S.indicator (1:Vec l → ℝ)
  have hg : Measurable g := measurable_const.indicator hs
  have hg' (x) : |g x| ≤ 1 := by by_cases h' : x ∈ S <;> simp [g,h']
  rw [ae_iff,← measureReal_eq_zero_iff,← integral_indicator_one hs,← (W.solve g hg hg' z).value]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  have he : (∫ t, (W.V x).value g z t ∂cubeLaw a) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [DR.ae_box] with t ht
    unfold DR.View.value
    split
    next hu =>
      have hout : (W.V x).join ((W.V x).A.solve z t) t ∉ S :=
        fun hn => hn ((W.V x).inside _ _ hu ht)
      exact Set.indicator_of_notMem hout _
    rfl
  rw [DR.View.read,he,mul_zero,Pi.zero_apply]

lemma mass_range {z : Vec a} (hz : D.massAt J h hb z ≠ 0) (i : Fin a) :
    |z i| ≤ axisCost p := by
  by_contra hs
  apply hz
  apply integral_eq_zero_of_ae
  filter_upwards [D.band_inside J h hb z,(D.band_split J h hb).on_output z] with x hx he
  exact False.elim (hs (he ▸ D.band_range J h hx i))

lemma mass_cont : Continuous (D.massAt J h hb) := by
  have hl : LipschitzWith ⟨exp (b^13),(exp_pos _).le⟩ (D.massAt J h hb) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq]
    apply D.massAt_lip J h hb dist_nonneg
    intro i
    rw [← Real.norm_eq_abs,← Pi.sub_apply,dist_eq_norm]
    exact norm_le_pi_norm _ _
  exact hl.continuous

end Products
end DN
end FourTerm
