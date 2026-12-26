module

public import FourTermBound.DVFiniteTransform

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000

namespace DX
open DG

lemma factor3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (c : ℂ)
    (a : α → ℂ) (b : β → ℂ) (d : γ → ℂ) :
    ∑ x, ∑ y, ∑ z, c * (a x * b y * d z) =
      c * ((∑ x, a x) * (∑ y, b y) * (∑ z, d z)) := by
  have h1 : (∑ x, a x) * (∑ y, b y) * (∑ z, d z) = ∑ x, ∑ y, ∑ z, a x * b y * d z := by
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum univ b (a x), sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
  rw [h1, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]

lemma sum_out {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (T : α → β → γ → δ → ℂ) :
    ∑ x, ∑ y, ∑ z, ∑ ξ, T x y z ξ = ∑ ξ, ∑ x, ∑ y, ∑ z, T x y z ξ := by
  calc ∑ x, ∑ y, ∑ z, ∑ ξ, T x y z ξ
      = ∑ x, ∑ y, ∑ ξ, ∑ z, T x y z ξ :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_comm
    _ = ∑ x, ∑ ξ, ∑ y, ∑ z, T x y z ξ := sum_congr rfl fun x _ => sum_comm
    _ = ∑ ξ, ∑ x, ∑ y, ∑ z, T x y z ξ := sum_comm

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The sum of a product of four functions over the parallelograms of a finite
group, with the two inner corners `y`, `z` and the first corner `x` as variables. -/
def square (f₀ f₁ f₂ f₃ : G → ℂ) : ℂ :=
  ∑ x, ∑ y, ∑ z, f₀ x * f₁ y * f₂ z * f₃ (y + z - x)

variable (C : Pairing G)

lemma coeff_eq (f : G → ℂ) (ξ : G) :
    C.coeff f ξ = (∑ x, f x * conj (C.χ ξ x)) / (Fintype.card G : ℂ) := by
  unfold Pairing.coeff cavg
  rw [card_univ, Complex.ofReal_natCast]

lemma sum_coeff (f : G → ℂ) (ξ : G) :
    ∑ x, f x * conj (C.χ ξ x) = (Fintype.card G : ℂ) * C.coeff f ξ := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [coeff_eq, mul_div_assoc', mul_div_cancel_left₀ _ hc]

omit [Fintype G] in
lemma chi_neg_left (ξ y : G) : conj (C.χ (-ξ) y) = C.χ ξ y := by
  rw [C.symm (-ξ) y, C.neg, Complex.conj_conj, C.symm]

lemma sum_coeff_neg (f : G → ℂ) (ξ : G) :
    ∑ y, f y * C.χ ξ y = (Fintype.card G : ℂ) * C.coeff f (-ξ) := by
  rw [← sum_coeff]
  exact sum_congr rfl fun y _ => by rw [chi_neg_left C]

/-- The parallelogram sum in Fourier coefficients. -/
theorem square_fourier (f₀ f₁ f₂ f₃ : G → ℂ) :
    square f₀ f₁ f₂ f₃ = (Fintype.card G : ℂ)^3 *
      ∑ ξ, C.coeff f₃ ξ * (C.coeff f₀ ξ * C.coeff f₁ (-ξ) * C.coeff f₂ (-ξ)) := by
  have h3 (x y z : G) : f₃ (y + z - x) =
      ∑ ξ, C.coeff f₃ ξ * (conj (C.χ ξ x) * C.χ ξ y * C.χ ξ z) := by
    rw [← C.invert f₃ (y + z - x)]
    unfold Pairing.poly
    refine sum_congr rfl fun ξ _ => ?_
    rw [C.sub, C.add]
    ring
  have e (x y z : G) : f₀ x * f₁ y * f₂ z * f₃ (y + z - x) = ∑ ξ,
      C.coeff f₃ ξ * ((f₀ x * conj (C.χ ξ x)) * (f₁ y * C.χ ξ y) * (f₂ z * C.χ ξ z)) := by
    rw [h3, mul_sum]
    exact sum_congr rfl fun ξ _ => by ring
  have e1 : square f₀ f₁ f₂ f₃ = ∑ ξ, ∑ x, ∑ y, ∑ z,
      C.coeff f₃ ξ * ((f₀ x * conj (C.χ ξ x)) * (f₁ y * C.χ ξ y) * (f₂ z * C.χ ξ z)) := by
    unfold square
    simp only [e]
    exact sum_out _
  rw [e1, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [factor3, sum_coeff C f₀ ξ, sum_coeff_neg C f₁ ξ, sum_coeff_neg C f₂ ξ]
  ring

/-- The parallelogram sum is small when the two outer functions have small
Fourier coefficients. -/
theorem square_bound (f₀ f₁ f₂ f₃ : G → ℂ) {θ₀ θ₃ : ℝ}
    (h₀ : ∀ ξ, ‖C.coeff f₀ ξ‖ ≤ θ₀) (h₃ : ∀ ξ, ‖C.coeff f₃ ξ‖ ≤ θ₃) :
    ‖square f₀ f₁ f₂ f₃‖ ≤ (Fintype.card G : ℝ)^3 *
      (θ₃ * θ₀ * ((Pairing.power f₁ + Pairing.power f₂)/2)) := by
  have hθ₀ : 0 ≤ θ₀ := (norm_nonneg _).trans (h₀ 0)
  have hθ₃ : 0 ≤ θ₃ := (norm_nonneg _).trans (h₃ 0)
  rw [square_fourier C, norm_mul, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) 3)
  have hterm (ξ : G) :
      ‖C.coeff f₃ ξ * (C.coeff f₀ ξ * C.coeff f₁ (-ξ) * C.coeff f₂ (-ξ))‖ ≤
        θ₃ * θ₀ * ((‖C.coeff f₁ (-ξ)‖^2 + ‖C.coeff f₂ (-ξ)‖^2)/2) := by
    rw [norm_mul, norm_mul, norm_mul]
    have ha := norm_nonneg (C.coeff f₁ (-ξ))
    have hb := norm_nonneg (C.coeff f₂ (-ξ))
    have hab : ‖C.coeff f₁ (-ξ)‖ * ‖C.coeff f₂ (-ξ)‖ ≤
        (‖C.coeff f₁ (-ξ)‖^2 + ‖C.coeff f₂ (-ξ)‖^2)/2 := by
      nlinarith only [sq_nonneg (‖C.coeff f₁ (-ξ)‖ - ‖C.coeff f₂ (-ξ)‖)]
    calc ‖C.coeff f₃ ξ‖ * (‖C.coeff f₀ ξ‖ * ‖C.coeff f₁ (-ξ)‖ * ‖C.coeff f₂ (-ξ)‖)
        = (‖C.coeff f₃ ξ‖ * ‖C.coeff f₀ ξ‖) *
            (‖C.coeff f₁ (-ξ)‖ * ‖C.coeff f₂ (-ξ)‖) := by ring
      _ ≤ (θ₃ * θ₀) * ((‖C.coeff f₁ (-ξ)‖^2 + ‖C.coeff f₂ (-ξ)‖^2)/2) :=
          mul_le_mul (mul_le_mul (h₃ ξ) (h₀ ξ) (norm_nonneg _) hθ₃) hab
            (mul_nonneg ha hb) (mul_nonneg hθ₃ hθ₀)
  have hneg (f : G → ℂ) : ∑ ξ, ‖C.coeff f (-ξ)‖^2 = Pairing.power f := by
    rw [C.parseval f]
    exact Equiv.sum_comp (Equiv.neg G) (fun ξ => ‖C.coeff f ξ‖^2)
  calc ‖∑ ξ, C.coeff f₃ ξ * (C.coeff f₀ ξ * C.coeff f₁ (-ξ) * C.coeff f₂ (-ξ))‖
      ≤ ∑ ξ, ‖C.coeff f₃ ξ * (C.coeff f₀ ξ * C.coeff f₁ (-ξ) * C.coeff f₂ (-ξ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ξ, θ₃ * θ₀ * ((‖C.coeff f₁ (-ξ)‖^2 + ‖C.coeff f₂ (-ξ)‖^2)/2) :=
        sum_le_sum fun ξ _ => hterm ξ
    _ = θ₃ * θ₀ * ((Pairing.power f₁ + Pairing.power f₂)/2) := by
        have e : ∀ ξ : G, θ₃ * θ₀ * ((‖C.coeff f₁ (-ξ)‖^2 + ‖C.coeff f₂ (-ξ)‖^2)/2) =
            θ₃ * θ₀ / 2 * ‖C.coeff f₁ (-ξ)‖^2 + θ₃ * θ₀ / 2 * ‖C.coeff f₂ (-ξ)‖^2 :=
          fun ξ => by ring
        simp only [e]
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hneg, hneg]
        ring

end DX
end FourTerm
