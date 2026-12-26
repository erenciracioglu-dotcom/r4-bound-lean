module

public import FourTermBound.DVFullShift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

lemma safe_cost (hb : 100 ≤ b) (ha : (a:ℝ) ≤ b) :
    exp (b^3)*exp (-(b^4)) +
      (exp (b^6)*changeCost b a + exp (b^3)*exp (-(b^4))) ≤ exp (-b) := by
  have hu : 1 ≤ b := by linarith only [hb]
  have h₁ : 8 ≤ exp b := by linarith only [hb,add_one_le_exp b]
  have h₂ : (a:ℝ) ≤ exp b := by linarith only [ha,add_one_le_exp b]
  have h₃ : exp (b^3)*exp (-(b^4)) ≤ exp (-(2*b)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [power_step hb (by decide : 3 < 4),le_self_pow₀ hu (by decide : (3:ℕ) ≠ 0),hb]
  have h₄ : exp (b^6)*exp (-(b^12/3)) ≤ exp (-(2*b)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [power_step hb (by decide : 6 < 12),le_self_pow₀ hu (by decide : (6:ℕ) ≠ 0),hb]
  have h₅ : exp (b^6)*(exp (b^12/2) * (8*(a*(exp (-(b^151))*exp (b^149))))) ≤
      exp (-(2*b)) := by
    apply le_trans (b:=exp (b^6)*(exp (b^12/2) *
      (exp b*(exp b*(exp (-(b^151))*exp (b^149)))))) (by gcongr)
    simp only [← exp_add,exp_le_exp]
    linarith only [power_step hb (by decide : 149 < 151),
      pow_le_pow_right₀ hu (by decide : 6 ≤ 149),pow_le_pow_right₀ hu (by decide : 12 ≤ 149),
      le_self_pow₀ hu (by decide : (149:ℕ) ≠ 0),hb]
  have hs : 5*exp (-(2*b)) ≤ exp (-b) := by
    apply le_trans (mul_le_mul_of_nonneg_right (show 5 ≤ exp b by linarith only [h₁]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only
  unfold changeCost
  linarith only [h₃,h₄,h₅,hs]

lemma Input.estimate (h : Input C b R U F N) (hm : Factors b N M) (hb : 100 ≤ b)
    (E : Expansion F b) (z : Pt a) (Z : Vec k)
    (hz : ∀ i, |(z i:ℝ)| ≤ 2*exp (5*b)*N i^2) :
    ‖(profile (R.sample U F g) (∏ i, M i : ℕ) z Z:ℂ) - full R U g M E z Z‖ ≤
      exp (b^3)*exp (-(b^4)) :=
  (invert_error (h.mesh_pos hm) E z (h.separate hm hz) Z).trans (h.cost hm hb z)

theorem comparison_of_spectra (hc : 100 ≤ C) (vertical : Vertical C) (counting : Counting C)
    (modulus : Modulus C) : Comparison C := by
  intro n a l d k b R U F g N M ha hl h hm
  have hb : 100 ≤ b := le_trans (by exact_mod_cast hc : (100:ℝ) ≤ C) h.threshold
  obtain ⟨E⟩ := vertical _ _ F b h.threshold h.data
  obtain ⟨q,A,hq,hq',hm'⟩ := modulus n a l d k b R U F g N M ha hl h hm E
  refine ⟨q,A,hq,hq',?_⟩
  intro z Z v hv
  by_cases hs : ∃ t ∈ U.support, R.products t = z ∨ R.products t = z+v
  · obtain ⟨hz,hw⟩ := h.either hv hs
    have hf := full_shift hb h.scale_pos E hq
      (fun u hu => counting n a l d k b R U F g N M ha hl h hm u (E.T u) (E.modes u hu))
      hm' hv z Z
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (full R U g M E (z+v) (Z+action A v)) _).trans
    apply le_trans _ (safe_cost hb h.axes)
    apply add_le_add (h.estimate hm hb E _ _ hw)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (full R U g M E z Z) _).trans
    apply add_le_add hf
    rw [norm_sub_rev]
    exact h.estimate hm hb E _ _ hz
  · push Not at hs
    have he (x : Pt a) (y : Vec k) (hx : ∀ t ∈ U.support, R.products t ≠ x) :
        profile (R.sample U F g) (∏ i, M i : ℕ) x y = 0 := by
      unfold profile Blocks.sample avg
      rw [sum_eq_zero (fun t ht => ite_eq_right (hx t ht)),zero_div,mul_zero]
    rw [he z Z (fun t ht => (hs t ht).1),he (z+v) _ (fun t ht => (hs t ht).2),
      sub_self,abs_zero]
    exact (exp_pos _).le

end DJ
end FourTerm
