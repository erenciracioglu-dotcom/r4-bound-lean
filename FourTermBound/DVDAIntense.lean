module

public import FourTermBound.DVDAMass
public import FourTermBound.DVDAMoments

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

lemma tangent (m : ℝ) (z : ℂ) :
    2*m*z.re - m^2 ≤ ‖z‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  linarith only [sq_nonneg (m-z.re),sq_nonneg z.im]

theorem pairs (C : Pairing G) (hf : ∀ x, ‖f x‖ ≤ 1) (A : Finset (G × G)) :
    (∑ y ∈ A, intensity C f y)^2 ≤ ∑ y ∈ A, ∑ z ∈ A, intensity C f (y-z) := by
  let m := ∑ y ∈ A, intensity C f y
  have h (x : G × G) :
      2*m*(intensity C f x*(signal C A x).re) - m^2*intensity C f x ≤
        intensity C f x * ‖signal C A x‖^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (tangent m _) (pos C f x))
    exact le_of_eq (by ring)
  have ht := sum_le_sum (s:=univ) (fun x _ => h x)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,first,second] at ht
  apply le_of_mul_le_mul_left _ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card G:ℝ))
  have hu := mul_le_mul_of_nonneg_left (mass C hf) (sq_nonneg m)
  unfold m at ht hu
  linarith only [ht,hu]

def level (C : Pairing G) (f : G → ℂ) (r : ℝ) :=
  univ.filter fun x => r ≤ intensity C f x

lemma mem : x ∈ level C f r ↔ r ≤ intensity C f x := by simp [level]

lemma weak (C : Pairing G) (hf : ∀ x, ‖f x‖ ≤ 1) (r : ℝ) :
    r * (level C f r).card ≤ Fintype.card G := by
  have h := sum_le_sum (s:=level C f r) fun x hx => mem.mp hx
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact h.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => pos C f x)).trans
    (mass C hf))

lemma capture (hf : ∀ x, ‖f x‖ ≤ 1) (ht : 0 < t) (hc : t ≤ C.cube f) :
    t/2 * Fintype.card G ≤ ∑ x ∈ level C f (t/2), intensity C f x := by
  have hh (x) : intensity C f x ^ 2 ≤
      (if t/2 ≤ intensity C f x then intensity C f x else 0) + t/2 * intensity C f x := by
    rw [sq]
    split
    · exact (mul_le_of_le_one_left (pos C f x) (cap C hf x)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (pos C f x)))
    next h =>
      rw [zero_add]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (pos C f x)
  have he := sum_le_sum (s:=univ) fun x _ => hh x
  rw [← fourth,sum_add_distrib,← sum_filter,← mul_sum] at he
  unfold level
  linarith only [he,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (Fintype.card G)),
    mul_le_mul_of_nonneg_left (mass C hf) (show 0 ≤ t/2 by positivity)]

end DG.Derivatives
end FourTerm
