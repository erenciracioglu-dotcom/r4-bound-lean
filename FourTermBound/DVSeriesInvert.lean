module

public import FourTermBound.DVSeriesOrtho
public import FourTermBound.DVInversion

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

variable {α : Type} {u : Finset α} {r : α → ℂ} {Z : α → Pos j → ℤ} {z : Pos j → ℤ}

def transform (u : Finset α) (r : α → ℂ) (Z : α → Pos j → ℤ) (M : ℕ) (x : Pos j → ℤ) :=
  cavg u fun i => r i * wave (summand (point M x) (Z i))

def atom (u : Finset α) (r : α → ℂ) (Z : α → Pos j → ℤ) (z : Pos j → ℤ) :=
  cavg u fun i => if Z i = z then r i else 0

def osc (M : ℕ) (x z : Pos j → ℤ) := wave (-summand (point M x) z)

theorem invert (hM : 0 < M) (hz : ∀ i ∈ u, ∀ k, |(Z i - z) k| < M) :
    ∑ x ∈ mesh j M, transform u r Z M x * osc M x z =
      (M:ℂ)^Fintype.card (Pos j) * atom u r Z z := by
  simp only [transform,osc,← cavg.mul_right]
  rw [DJ.sum_cavg,atom,← cavg.mul]
  apply cavg.congr
  intro i hi
  simp only [mul_assoc,← wave.add,← sub_eq_add_neg,← map_sub,← mul_sum,orthogonal hM _ (hz i hi),
    sub_eq_zero]
  split <;> simp [mul_comm]

def coefficient (M : ℕ) (S : ℝ) (c : (Pos j → ℤ) → ℂ) (x : Pos j → ℤ) :=
  ((S:ℂ)/M)^Fintype.card (Pos j) * c x

def value (S : ℝ) (u : Finset α) (r : α → ℂ) (Z : α → Pos j → ℤ) (z : Pos j → ℤ) :=
  (S:ℂ)^Fintype.card (Pos j) * atom u r Z z

lemma expand (hM : 0 < M) (hz : ∀ i ∈ u, ∀ k, |(Z i - z) k| < M) :
    value S u r Z z =
      ∑ x ∈ mesh j M, coefficient M S (transform u r Z M) x * osc M x z := by
  simp only [coefficient,mul_assoc,← mul_sum,invert hM hz,value]
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ (by exact_mod_cast hM.ne')]

lemma coefficient_le (hS : 1 ≤ S) (hm : S ≤ M) (x : Pos j → ℤ) :
    ‖coefficient M S c x‖ ≤ ‖c x‖ := by
  rw [coefficient,norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ S),Complex.norm_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
    (div_le_one_of_le₀ hm (Nat.cast_nonneg _)))

end Series
end Cubes
end FourTerm
