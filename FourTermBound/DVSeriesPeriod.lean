module

public import FourTermBound.DVSpectralLevel

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}
variable {c : (Pos j → ℤ) → ℂ}

def period (S a : ℝ) := ⌈exp (2*a^3)*S⌉₊

structure Safe (M : ℕ) (S a : ℝ) : Prop where
  pos : 0 < M
  lo : S ≤ M
  hi : (M:ℝ) ≤ exp (3*a^3)*S
  strict : (8+exp (a^3))*S < M

lemma safe (ha : 100 ≤ a) (hS : 1 ≤ S) : Safe (period S a) S a := by
  have ha' : a ≤ a^3 := le_self_pow₀ (by linarith) (by decide)
  have he : 100 ≤ exp (a^3) := by linarith only [ha,ha',add_one_le_exp (a^3)]
  have hu : 100 ≤ exp (2*a^3) := by linarith only [ha,ha',add_one_le_exp (2*a^3)]
  have hs : 0 < S := by linarith
  have h₀ := Nat.le_ceil (exp (2*a^3)*S)
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ exp (2*a^3)*S by positivity)
  have h₂ := (le_mul_of_one_le_left hs.le (show 1 ≤ exp (2*a^3) by linarith)).trans h₀
  refine ⟨by exact_mod_cast hs.trans_le h₂,h₂,?_,?_⟩
  · apply h₁.le.trans
    rw [show 3*a^3 = a^3+2*a^3 by ring,exp_add,mul_assoc]
    nlinarith only [hS,hu,he,mul_le_mul_of_nonneg_right he
      (show 0 ≤ exp (2*a^3)*S by positivity),
      le_mul_of_one_le_left hs.le (show 1 ≤ exp (2*a^3) by linarith)]
  apply lt_of_lt_of_le _ h₀
  apply mul_lt_mul_of_pos_right _ hs
  rw [two_mul,exp_add]
  nlinarith only [he]

lemma Safe.no_wrap {u v : Pos j → ℤ} (h : Safe M S a)
    (hu : ∀ k, |(u k:ℝ)| ≤ 8*S) (hv : ∀ k, |(v k:ℝ)| ≤ exp (a^3)*S) :
    ∀ k, |(u-v) k| < M := by
  intro k
  have ht := (abs_sub _ _).trans (add_le_add (hu k) (hv k))
  rw [← add_mul] at ht
  rw [Pi.sub_apply]
  exact_mod_cast ht.trans_lt h.strict

end Series
end Cubes
end FourTerm
