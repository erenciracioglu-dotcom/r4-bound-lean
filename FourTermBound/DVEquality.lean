module

public import FourTermBound.DVActual

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
namespace Smoothing
variable {a d n : ℕ} {x : ℝ} {S : Vec a} {e : Fin a → Vec d → ℝ}
    {W : Vec n → Vec d → ℝ}

def dtLip (x : ℝ) := exp (x^250)

def exactMask (S : Vec a) (e : Fin a → Vec d → ℝ) (p : Pt a) :=
  kernel (fun _ => 1) 1 (fun i b => S i * e i b) p

lemma exactMask_cap (S : Vec a) (e : Fin a → Vec d → ℝ) (p : Pt a) (b : Vec d) :
    0 ≤ exactMask S e p b ∧ exactMask S e p b ≤ 1 :=
  shape_range zero_lt_one _

lemma exactMask_value (p z : Pt a) (b : Vec d) (hs : ∀ i, 0 < S i)
    (he : ∀ i, e i b = z i / S i) :
    exactMask S e p b = if p = z then 1 else 0 := by
  have h₁ (i : Fin a) : S i * e i b = z i := by
    rw [he,mul_div_cancel₀ _ (hs i).ne']
  simp only [exactMask,kernel,shape,h₁,div_one]
  by_cases hp : p = z
  · subst p
    simp [tent]
  · rw [ite_eq_right hp]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
    apply prod_eq_zero (mem_univ i)
    apply tent_off zero_lt_one
    rw [← Int.cast_sub]
    exact_mod_cast (by rw [abs_eq_max_neg,le_max_iff]; omega : (1:ℤ) ≤ |p i-z i|)

lemma exactMask_lip (p : Pt a) (hs : ∀ i, 0 < S i) (hs' : ∀ i, S i ≤ exp (x^100000))
    (he : ∀ i, Lip (e i) (dtLip x)) :
    Lip (exactMask S e p) (a*(exp (x^100000) * dtLip x)) := by
  have h (i : Fin a) : Lip (fun b => S i * e i b) (exp (x^100000) * dtLip x) := by
    intro u v r hr h
    rw [← mul_sub,abs_mul,abs_of_pos (hs i),mul_assoc]
    exact mul_le_mul (hs' i) (he i u v r hr h) (abs_nonneg _) (exp_pos _).le
  simpa only [div_one,exactMask] using kernel_lip (fun _ => 1) p zero_lt_one h

lemma mask_growth (hx : 100 ≤ x) (ha : (a:ℝ) ≤ x) :
    dtLip x + a*(exp (x^100000) * dtLip x) ≤ earlyLip x := by
  have hp : 1 ≤ x := by linarith only [hx]
  have h₁ : 1 ≤ x^100000 := one_le_pow₀ hp
  have h₂ := pow_le_pow_right₀ hp (by decide : 250 ≤ 100000)
  have h₃ := le_self_pow₀ hp (by decide : (100000:ℕ) ≠ 0)
  have h₄ : (a:ℝ) ≤ exp (x^100000) := by linarith only [ha,h₃,add_one_le_exp (x^100000)]
  unfold earlyLip dtLip
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₄ (by positivity)))
  rw [← exp_add,← exp_add]
  apply le_trans (b:=2*exp (3*x^100000))
  · rw [two_mul]
    exact add_le_add (exp_monotone (by linarith only [h₁,h₂]))
      (exp_monotone (by linarith only [h₁,h₂]))
  · apply le_trans (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [h₁,power_step hx (by decide : 100000 < 100004)]

lemma dt_lip_le (hx : 100 ≤ x) : dtLip x ≤ earlyLip x :=
  exp_monotone (pow_le_pow_right₀ (by linarith only [hx]) (by decide))

def withMask (W : Vec n → Vec d → ℝ) (S : Vec a) (e : Fin a → Vec d → ℝ) (p : Pt a) :=
  fun y b => W y b * exactMask S e p b

lemma withMask_regular (p : Pt a) (hs : ∀ i, 0 < S i) (hs' : ∀ i, S i ≤ exp (x^100000))
    (he : ∀ i, Lip (e i) (dtLip x)) (hx : 100 ≤ x) (ha : (a:ℝ) ≤ x)
    (hw : MaskBounds W (dtLip x)) : MaskBounds (withMask W S e p) (earlyLip x) := by
  refine ⟨?_,?_,fun b => ((hw.left b).factor _ (exactMask_cap S e p b)).increase
    (dt_lip_le hx),fun y => ((hw.right y).mul (exactMask_lip p hs hs' he)
    (hw.cap y) (exactMask_cap S e p)).increase (mask_growth hx ha)⟩
  · intro y b
    have h := exactMask_cap S e p b
    have h' := hw.cap y b
    exact ⟨mul_nonneg h'.1 h.1,(mul_le_of_le_one_right h'.1 h.2).trans h'.2⟩
  · intro y b h
    exact hw.stop y b (left_ne_zero_of_mul h)

end Smoothing
end FourTerm
