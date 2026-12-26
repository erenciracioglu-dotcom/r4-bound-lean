module

public import FourTermBound.DVDQ

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DQ
variable {j s n a d k p e q r : ℕ} {D : System j s n a d k} {W : Inverse D} {x : ℝ}

lemma rank_scale (h : 100 ≤ B p) :
    100 ≤ (rank p:ℝ) ∧ (rank p:ℝ)^131 ≤ B p := by
  have hp : 2 ≤ p := by
    by_contra! hn
    have h₁ : (p:ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by omega)
    have h₂ : B p ≤ 1 := pow_le_one₀ (Nat.cast_nonneg p) h₁
    exact (not_le.mpr (by norm_num : (1:ℝ) < 100)) (h.trans h₂)
  have h₀ : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  rw [rank,Nat.cast_pow,B,← pow_mul]
  refine ⟨?_,pow_le_pow_right₀ h₀ (by decide)⟩
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp
  exact (show (100:ℝ) ≤ 2^7 by norm_num).trans
    ((pow_le_pow_left₀ (by norm_num) h₂ 7).trans (pow_le_pow_right₀ h₀ (by decide)))

attribute [local irreducible] B rank

def linearPlan {D : System j s n 0 d k} (W : Inverse D) (q : ℕ) : Plan W q where
  g _ := 1
  A := 0
  pos _ := Nat.one_pos
  divides _ := one_dvd _
  periodic _ _ _ := rfl
  move i u v y := by
    have he : times 1 y = 0 := Subsingleton.elim _ _
    have hl : linear (0 : Fin k → Pt 0) (0 : Pt 0) = 0 := by ext; simp [linear]
    refine ⟨id,fun _ => rfl,fun _ _ h => h,fun t => ?_⟩
    simp only [id_eq,he,hl,add_zero]
    exact ⟨Matches.same _ _,Matches.same _ _,Matches.same _ _⟩

lemma plans_at_rank (h : Suitable D (B p) (rank p)) (hx : 100 ≤ B p)
    (W : Inverse D) : PrimePlans W (rank p) := by
  intro q e hp he hd
  rcases Nat.eq_zero_or_pos a with ha|ha
  · subst a
    have hh : 0 ≤ fee (rank p) q := le_trans (by positivity) (fee_lower hp _)
    refine ⟨linearPlan W _,?_⟩
    simp only [Plan.weight,linearPlan,Nat.cast_one,one_pow,
      avg.const (cube_nonempty _ (pow_pos hp.pos e)),mul_zero,zero_mul,pow_zero,one_mul]
    exact one_le_exp_iff.mpr hh
  · have hr := h.rank
    unfold Nstar at hr
    have h₁ : a+(d+k) ≤ rank p := by
      have ht : a+(d+k) ≤ (a+(d+k))^2 := le_self_pow₀ (by omega) (by decide)
      omega
    have h₂ := (rank_scale hx).1
    exact (local_motion _ _ _ _ _ _ _ D W q e ha hp he hd h.rank h.good).prime
      h₂ hp ha ((Nat.cast_le.mpr h₁).trans (le_self_pow₀ (by linarith only [h₂]) (by decide)))

lemma tight_amount (h : Suitable D x (rank p)) (hx : 100 ≤ x)
    (hr : 100 ≤ (rank p:ℝ)) (hb : (rank p:ℝ)^131 ≤ x) :
    (D.h:ℝ)^j * amount a D.h D.M (rank p) ≤ exp (x^12) := by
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
  apply (mul_le_mul hs (mul_le_mul ht (exp_monotone (total_fee _ hr)) (exp_pos _).le (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp,← pow_add,← pow_add]
  change x^6 + (x^11 + (rank p:ℝ)^131) ≤ x^12
  apply (add_le_add le_rfl (add_le_add le_rfl hb)).trans
  linarith only [power_step hx (by decide : 11 < 12),hx,one_le_pow₀ h₀ (n:=11),
    le_self_pow₀ h₀ (by decide : (11:ℕ) ≠ 0),pow_le_pow_right₀ h₀ (by decide : 6 ≤ 11)]

end DQ
end FourTerm
