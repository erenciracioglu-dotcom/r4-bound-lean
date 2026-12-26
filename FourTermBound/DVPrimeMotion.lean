module

public import FourTermBound.DVPrimeProd
public import FourTermBound.DVMotion

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j s n a d k r C : ℕ} {x : ℝ} {D : System j s n a d k} {W : Inverse D}

lemma Suitable.bounds (h : Suitable D x r) :
    (j:ℝ) ≤ x^3 ∧ (a:ℝ) + d + k ≤ x^3 ∧ log D.h ≤ x^3 := by
  have hl : 0 ≤ log D.h := log_nonneg (by exact_mod_cast D.step)
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [h.count,hl,Nat.cast_nonneg (α:=ℝ) D.m,Nat.cast_nonneg (α:=ℝ) j,
      Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) k,
      Nat.cast_nonneg (α:=ℝ) (n+s)]

lemma Suitable.amount_le (h : Suitable D x r) (hx : 100 ≤ x) :
    (D.h:ℝ)^j * amount a D.h D.M x ≤ exp (x^150) := by
  obtain ⟨hj,ha,hl⟩ := h.bounds
  have h₀ : 1 ≤ x := by linarith only [hx]
  have hu : ((2*a*(a+1):ℕ):ℝ) ≤ x^8 := by
    have h₂ := power_step hx (by decide : 3 < 4)
    have h₃ := one_le_pow₀ h₀ (n:=3)
    have h₄ : (a:ℝ) ≤ x^3 := by linarith only [ha,Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) k]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      show (8:ℕ) = 4+4 by rfl,pow_add]
    exact mul_le_mul (by linarith only [h₂,h₃,h₄]) (by linarith only [h₂,h₃,h₄])
      (by positivity) (by positivity)
  have h' := (log_le_iff_le_exp (by exact_mod_cast D.step : (0:ℝ) < D.h)).mp hl
  have hs := DT.price_pow (Nat.cast_nonneg _) h' hj (by positivity)
  have ht := DT.price_pow (Nat.cast_nonneg _) h' hu (by positivity)
  rw [amount,Nat.gcd_eq_right D.divides]
  apply (mul_le_mul hs (mul_le_mul ht (exp_monotone (total_fee _ hx)) (exp_pos _).le (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp,← pow_add,← pow_add]
  change x^6 + (x^11 + x^131) ≤ x^150
  linarith only [power_step hx (by decide : 131 < 150),
    pow_le_pow_right₀ h₀ (by decide : 6 ≤ 131),pow_le_pow_right₀ h₀ (by decide : 11 ≤ 131),
    one_le_pow₀ h₀ (n:=131)]

def PrimeMotion (C : ℕ) : Prop :=
  ∀ (j s n a d k r : ℕ) (D : System j s n a d k) (W : Inverse D) (x : ℝ),
    0 < a → 100 ≤ x → (C:ℝ) ≤ x → Suitable D x r → PrimePlans W x

theorem PrimeMotion.motion (h : PrimeMotion C) : Motion C := by
  intro j s n a d k r D W x ha hx hc hs
  obtain ⟨P,hP⟩ := (h _ _ _ _ _ _ _ _ W _ ha hx hc hs).combine D.M (dvd_refl _)
  exact ⟨P.transport x ((mul_le_mul_of_nonneg_left hP (by positivity)).trans
    (hs.amount_le hx))⟩

end DQ
end FourTerm
