module

public import FourTermBound.DVXCubicBill

@[expose] public section

/-!
# The class of local functions at the sizes of the bill

Written by Claude (step C2 for `SampleContacts`). The slice estimate at order
three holds for the whole class `MixTest` at the sizes of the bill. That class
contains the tests along an orbit with data bound `b` and also the single
vertical modes of such a test along an orbit, which are the local functions the
DS note pairs with the model.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

open Grid DJ
open scoped ComplexConjugate

variable {m d k : ℕ} {F : Test d k} {u : Pt k} {T : Vec d → ℂ} {b : ℝ}

/-- The local functions on a slice for which the estimate at order three is
proved: `MixTest` at the sizes of the bill. -/
def BillTest (m : ℕ) (b : ℝ) (χ : Pt m → ℂ) : Prop :=
  MixTest m (exp (14*b*(2*b^29))) (4 * exp (14*b*(60*b^30)) + 2)
    (4 * exp (-(60*b^30))) (exp (-(2*b^29))) χ

lemma BillTest.cap {χ : Pt m → ℂ} (h : BillTest m b χ) (z : Pt m) : ‖χ z‖ ≤ 1 := h.1 z

/-- A test along an orbit with data bound `b` is such a function. -/
theorem LocalTest.bill {χ : Pt m → ℂ} (hb : (10:ℝ)^600 ≤ b) (h : LocalTest m b χ) :
    BillTest m b χ := by
  obtain ⟨d',k',F',g,hF,he⟩ := h
  obtain rfl : χ = fun z => ((g.test F' z : ℝ) : ℂ) := funext he
  exact bill_mix hb hF g

/-- A single vertical mode of a test with data bound `b`, along an orbit, is
such a function, for every mode bound up to `b^6`. -/
theorem mode_bill {b₁ : ℝ} (hb : (10:ℝ)^600 ≤ b) (hF : Data F b) (hm : Mode F b₁ u T)
    (h0 : 0 ≤ b₁) (h1 : b₁ ≤ b^6) (g : Orbit m d k) :
    BillTest m b (modeValue g u T) := by
  have h4 : (10:ℝ)^4 ≤ b := huge_ge hb
  have hb1 : (1:ℝ) ≤ b := le_trans (by norm_num) h4
  have hb0 : (0:ℝ) ≤ b := le_trans (by norm_num) hb1
  have h100 : (100:ℝ) ≤ b := le_trans (by norm_num) h4
  have g1 : b ≤ b^29 := le_self_pow₀ hb1 (by norm_num)
  have g2 : 100 * b^29 ≤ b^30 := step_pow hb1 h100 (by norm_num)
  have h5 : b₁^5 ≤ (b^6)^5 := pow_le_pow_left₀ h0 h1 5
  have hS : ∀ v' : Vec d, Bounded v' 1 →
      (∑ l, |kappa F.G u v' l|) ≤ b * (b * (b * (exp ((b^6)^5) * exp b))) := by
    intro v' hv
    refine (kappa_sum_le (exp_pos _).le (exp_pos _).le hm.small hF.coeff hv).trans ?_
    have hd : (d:ℝ) ≤ b := hF.horiz
    have hk : (k:ℝ) ≤ b := hF.central
    have he : exp (b₁^5) * exp b ≤ exp ((b^6)^5) * exp b :=
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr h5) (exp_pos _).le
    have s1 : (d:ℝ) * (exp (b₁^5) * exp b) ≤ b * (exp ((b^6)^5) * exp b) :=
      mul_le_mul hd he (by positivity) hb0
    have s2 : (k:ℝ) * ((d:ℝ) * (exp (b₁^5) * exp b)) ≤
        b * (b * (exp ((b^6)^5) * exp b)) :=
      mul_le_mul hk s1 (by positivity) hb0
    exact mul_le_mul hd s2 (by positivity) hb0
  have hΛ : 2 + 2 * exp b₁ + 8 * (b * (b * (b * (exp ((b^6)^5) * exp b)))) ≤
      2 * exp (2*b^30) := by
    have hl := bill_lip hb
    have he1 : exp b₁ ≤ exp (b^6) := exp_le_exp.mpr h1
    linarith only [hl,he1]
  have hdiff : DiffHull m (4 * exp (14*b*(60*b^30)) + 2) (4 * exp (-(60*b^30)))
      (modeValue g u T) :=
    mode_diff hm g hS hF.horiz (by linarith only [g1,g2,h100])
      (hF.horiz.trans (by linarith only [g1,g2,h100])) hΛ (by linarith only [g1,g2,h100])
  show (∀ z : Pt m, ‖modeValue g u T z‖ ≤ 1) ∧ MixHull m _ _ _ _ _
  refine ⟨fun z => ?_,?_⟩
  · show ‖T (g.X z) * wave (rowValue u (g.Z z))‖ ≤ 1
    rw [norm_mul,wave.norm,mul_one]
    exact hm.cap _
  · show ∃ (N : ℕ) (c : Fin N → ℂ) (Tm : Fin N → Pt m → ℂ), (∑ j, ‖c j‖) ≤ _ ∧
      (∀ j, DiffHull m _ _ (Tm j)) ∧ ∀ z, ‖modeValue g u T z - ∑ j, c j * Tm j z‖ ≤ _
    refine ⟨1,fun _ => 1,fun _ => modeValue g u T,?_,fun _ => hdiff,fun z => ?_⟩
    · simp only [Fin.sum_univ_one,norm_one]
      exact one_le_exp (by positivity)
    · simp only [Fin.sum_univ_one,one_mul,sub_self,norm_zero]
      exact (exp_pos _).le

end DX

end FourTerm
