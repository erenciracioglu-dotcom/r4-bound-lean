module

public import FourTermBound.DVPrimeFee

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j s n a d k q r h p e : ℕ} {x : ℝ} {D : System j s n a d k} {W : Inverse D}

def amount (a h q : ℕ) (x : ℝ) :=
  (q.gcd h:ℝ)^(2*a*(a+1)) * exp (∑ p ∈ q.primeFactors, fee x p)

lemma amount_mul (a h : ℕ) (x : ℝ) (hc : q.Coprime r) (hh : 0 < h) :
    amount a h q x * amount a h r x ≤ amount a h (q*r) x := by
  have hd : q.gcd h * r.gcd h ∣ (q*r).gcd h := by
    rw [Nat.dvd_gcd_iff]
    exact ⟨Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _),
      (Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) hc).mul_dvd_of_dvd_of_dvd
        (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)⟩
  have he := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hh) hd
  unfold amount
  rw [hc.primeFactors_mul,sum_union hc.disjoint_primeFactors,exp_add,mul_mul_mul_comm,← mul_pow,
    ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr he) _)
    (by positivity)

def Plan.one (W : Inverse D) : Plan W 1 where
  g _ := 1
  A := 0
  pos _ := Nat.one_pos
  divides _ := dvd_refl _
  periodic _ _ _ := rfl
  move _ _ _ _ := ⟨id,fun _ => rfl,fun _ _ h => h,fun _ =>
    ⟨fun _ => by simp,fun _ => by simp,fun _ => by simp⟩⟩

lemma Plan.one_weight (W : Inverse D) : (one W).weight = 1 := by
  simp only [weight,one,Nat.cast_one,one_pow,avg.const (cube_nonempty _ Nat.one_pos)]

def PrimePlans (W : Inverse D) (x : ℝ) : Prop :=
  ∀ (p e : ℕ), p.Prime → 0 < e → p^e ∣ D.M →
    ∃ P : Plan W (p^e), P.weight ≤ ((p^e).gcd D.h:ℝ)^(2*a*(a+1)) * exp (fee x p)

theorem PrimePlans.combine (h : PrimePlans W x) (q : ℕ) (hd : q ∣ D.M) :
    ∃ P : Plan W q, P.weight ≤ amount a D.h q x := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => exact (D.positive.ne' (zero_dvd_iff.mp hd)).elim
  | prime_pow p e hp =>
    cases e with
    | zero =>
      rw [pow_zero]
      refine ⟨Plan.one W,?_⟩
      simp [Plan.one_weight,amount]
    | succ e =>
      obtain ⟨P,hP⟩ := h _ _ hp (Nat.succ_pos e) hd
      exact ⟨P,by simpa only [amount,Nat.primeFactors_pow_succ,hp.primeFactors,sum_singleton] using hP⟩
  | coprime q r hq hr hc h₁ h₂ =>
    obtain ⟨P,hP⟩ := h₁ ((dvd_mul_right q r).trans hd)
    obtain ⟨R,hR⟩ := h₂ ((dvd_mul_left r q).trans hd)
    refine ⟨P.join R hc,?_⟩
    rw [Plan.weight_join _ _ _ (by omega) (by omega)]
    exact (mul_le_mul hP hR R.weight_nonneg (P.weight_nonneg.trans hP)).trans
      (amount_mul _ _ _ hc D.step)

end DQ
end FourTerm
