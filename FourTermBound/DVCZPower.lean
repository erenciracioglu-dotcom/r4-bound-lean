module

public import FourTermBound.DVCZBoost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
variable {G : Type} {X : Finset G} {F W : G → G → ℝ}
  {b c δ : ℝ} {k n : ℕ}

namespace Amplify

variable {η : ℝ}

lemma pay (hn : 0 < n) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hk : (k:ℝ)*δ ≤ 1/2)
    (hc : 1/2 ≤ c) (hh : (k:ℝ)*(1-c) ≤ 1/2) (hp : 16 ≤ (k:ℝ)*η) :
    (1+δ)^(k*n+1) ≤ ((k:ℝ)*c^k)^n*c*η^n := by
  have h₁ : (1+δ)^k ≤ 2 := by
    apply (pow_le_pow_left₀ (by positivity)
      (show 1+δ ≤ exp δ by linarith only [add_one_le_exp δ]) k).trans
    rw [← exp_nat_mul]
    exact (exp_monotone hk).trans ((exp_bound_div_one_sub_of_interval (by norm_num)
      (by norm_num)).trans (by norm_num))
  have h₂ : 1/2 ≤ c^k := by
    have hs := one_add_mul_le_pow (show (-2:ℝ) ≤ c-1 by linarith only [hc]) k
    rw [show 1+(c-1)=c by ring] at hs
    linarith only [hs,hh]
  have h₃ : 2*4 ≤ (k:ℝ)*c^k*η := by
    linarith only [hp,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (k:ℝ)*η by positivity)]
  rw [pow_succ,pow_mul,mul_right_comm _ c,← mul_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ n)
    (show 1+δ ≤ 2 by linarith only [hd']) (by positivity) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) h₃ n) (show 0 ≤ c by linarith only [hc]))
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (by norm_num) (mul_le_mul (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 4) hn.ne')
    hc (by norm_num) (by positivity))

theorem high (hn : 0 < n) (heven : Even n)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hk : (k:ℝ)*δ ≤ 1/2)
    (hc : 1/2 ≤ c) (hc' : c ≤ 1) (hh : (k:ℝ)*(1-c) ≤ 1/2)
    (hp : 16 ≤ (k:ℝ)*η)
    (h : ∀ n : ℕ, 0 ≤ pairSum X X (fun x y => F x y ^ n))
    (large : size X * size X * η^n ≤ pairSum X X (fun x y => F x y ^ n))
    (hw : ∀ x ∈ X, ∀ y ∈ X, c + F x y ≤ W x y) :
    size X * size X * (1+δ)^(k*n+1) ≤ pairSum X X (fun x y => W x y ^ (k*n+1)) := by
  have h₀ : 0 ≤ c := by linarith only [hc]
  have ht := block h h₀ hc' 0 k n
  rw [Nat.zero_add] at ht
  have ho : Odd (k*n+1) := by
    obtain ⟨l,rfl⟩ := heven
    exact ⟨k*l,by ring⟩
  apply le_trans _ (ht.trans ?_)
  · apply (mul_le_mul_of_nonneg_left (pay hn hd hd' hk hc hh hp) (mul_self_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left large
      (show 0 ≤ ((k:ℝ)*c^k)^n*c by positivity))
    exact le_of_eq (by ring)
  apply pair_mono
  intro x hx y hy
  rw [pow_zero,one_mul]
  exact ho.pow_le_pow.mpr (hw x hx y hy)

end Amplify
end CZ
end FourTerm
