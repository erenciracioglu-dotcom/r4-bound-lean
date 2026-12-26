module

public import FourTermBound.DVRough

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

variable {x H : ℝ} {q Q : ℕ}

lemma separate_integer (hb : 100 ≤ b) :
    exp (b^33) * (exp (b^18)/(exp (b^200))^2) + exp (b^18) * exp (-(b^20)) < 1 := by
  have hu : 1 ≤ b := by linarith only [hb]
  have h₁ := power_step hb (by decide : 33 < 200)
  have h₂ := pow_le_pow_right₀ hu (by decide : 18 ≤ 33)
  have h₃ := le_self_pow₀ hu (by decide : (18:ℕ) ≠ 0)
  have h₄ := power_step hb (by decide : 18 < 20)
  apply lt_of_le_of_lt (b:=exp (-b) + exp (-b))
  · simp only [sq (exp _),← exp_add,← exp_sub]
    apply add_le_add <;> rw [exp_le_exp] <;> linarith only [h₁,h₂,h₃,h₄,hb]
  · rw [← two_mul,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
    linarith only [hb,add_one_le_exp b]

theorem realign (hb : 100 ≤ b) (hh : exp (b^200) ≤ H)
    (hq : 0 < q) (hq' : (q:ℝ) ≤ exp (b^33)) (ha : Approximate x H (b^18))
    (he : |residual (q*x)| ≤ exp (-(b^20))) :
    ∃ z : ℤ, |x-z/q| ≤ exp (b^149)/H^2 := by
  obtain ⟨p,y,hp,hp',hy⟩ := ha
  have hh' := (exp_pos _).trans_le hh
  have h₀ : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  have h₁ : 1 ≤ |(p:ℝ)| := by
    exact_mod_cast (show 1 ≤ |p| from Int.add_one_le_iff.mpr (abs_pos.mpr hp))
  have h₂ : |(p:ℝ)*x-y| ≤ exp (b^18)/H^2 :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hy)
  let z := nearest (q*x)
  have hz : (p:ℝ)*z = q*y := by
    have he' : |(p:ℝ)*z - q*y| < 1 := by
      rw [show (p:ℝ)*z - q*y = q*(p*x-y)-p*residual (q*x) by unfold z residual; ring]
      apply (abs_sub _ _).trans_lt
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      apply lt_of_le_of_lt _ (separate_integer hb)
      exact add_le_add (mul_le_mul hq' (h₂.trans (by gcongr)) (abs_nonneg _) (exp_pos _).le)
        (mul_le_mul hp' he (abs_nonneg _) (exp_pos _).le)
    have ht : |p*z-q*y| < (1:ℤ) := by exact_mod_cast he'
    have hi : p*z = (q:ℤ)*y := by rw [abs_lt] at ht; omega
    exact_mod_cast hi
  have eq : (z:ℝ)/q = y/p := by
    rw [div_eq_div_iff (by positivity) h₀]
    linarith only [hz]
  refine ⟨z,?_⟩
  rw [eq,show x - (y:ℝ)/p = ((p:ℝ)*x-y)/p by field_simp,abs_div]
  apply (div_le_self (abs_nonneg _) h₁).trans
  apply h₂.trans
  exact div_le_div_of_nonneg_right (exp_monotone
    (pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ b) (by decide))) (sq_nonneg _)

lemma enlarge {ε : ℝ} (hq : 0 < q) (hQ : 0 < Q) (hd : q ∣ Q)
    (h : ∃ z : ℤ, |x-z/q| ≤ ε) : ∃ z : ℤ, |x-z/Q| ≤ ε := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨t,ht⟩ := hd
  refine ⟨z*t,?_⟩
  have he : ((z*t:ℤ):ℝ)/Q = z/q := by
    rw [div_eq_div_iff (by positivity) (by positivity),Int.cast_mul,Int.cast_natCast,ht,Nat.cast_mul]
    ring
  rwa [he]

end DJ
end FourTerm
