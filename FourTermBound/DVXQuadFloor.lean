module

public import FourTermBound.DVXIntPoly

@[expose] public section

/-!
# The whole-number part of a real quadratic polynomial

Written by Claude (step C7 for `SampleContacts`, part a4 of the plan in the
work log). A real polynomial of degree at most two on integer points is
split, coefficient by coefficient, into a polynomial with whole-number
coefficients (`quadFloor`) and a remainder whose coefficients lie between
zero and one (`quadFract`). The first is an integer quadratic polynomial in
the sense of `IntQuad`; the second is bounded by the square of one plus the
sum of the sizes of the variables. This is the rounding that keeps the left
factor of the raw form bounded: the whole-number part is absorbed by the
whole-number shift of `window_contact_shift`.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

variable {n : ℕ}

/-- The whole-number part of a real quadratic polynomial, coefficient by
coefficient. -/
def quadFloor (Q : Quad n) (x : Pt n) : ℤ :=
  ⌊Q.c⌋ + ∑ i, ⌊Q.l i⌋ * x i + ∑ i, ∑ j, ⌊Q.q i j⌋ * x i * x j

/-- What is left of a real quadratic polynomial after `quadFloor`. -/
def quadFract (Q : Quad n) (x : Pt n) : ℝ :=
  Int.fract Q.c + ∑ i, Int.fract (Q.l i) * (x i : ℝ) +
    ∑ i, ∑ j, Int.fract (Q.q i j) * (x i : ℝ) * (x j : ℝ)

lemma quadFloor_intQuad (Q : Quad n) : IntQuad (quadFloor Q) :=
  ⟨⌊Q.c⌋,fun i => ⌊Q.l i⌋,fun i j => ⌊Q.q i j⌋,fun _ => rfl⟩

lemma quad_split (Q : Quad n) (x : Pt n) :
    Q.eval x = quadFract Q x + (quadFloor Q x : ℝ) := by
  have e0 : Q.c = Int.fract Q.c + (⌊Q.c⌋ : ℝ) := (Int.fract_add_floor _).symm
  have e1 : ∑ i, Q.l i * (x i : ℝ) =
      ∑ i, Int.fract (Q.l i) * (x i : ℝ) + ∑ i, (⌊Q.l i⌋ : ℝ) * (x i : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_mul,Int.fract_add_floor]
  have e2 : ∑ i, ∑ j, Q.q i j * (x i : ℝ) * (x j : ℝ) =
      ∑ i, ∑ j, Int.fract (Q.q i j) * (x i : ℝ) * (x j : ℝ) +
        ∑ i, ∑ j, (⌊Q.q i j⌋ : ℝ) * (x i : ℝ) * (x j : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← add_mul,← add_mul,Int.fract_add_floor]
  simp only [Quad.eval,quadFract,quadFloor,Int.cast_add,Int.cast_sum,Int.cast_mul]
  linarith

lemma quadFract_bound (Q : Quad n) (x : Pt n) :
    |quadFract Q x| ≤ (1 + ∑ i, |(x i : ℝ)|) ^ 2 := by
  have hs : 0 ≤ ∑ i, |(x i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h0 : |Int.fract Q.c| ≤ 1 := by
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have h1 : |∑ i, Int.fract (Q.l i) * (x i : ℝ)| ≤ ∑ i, |(x i : ℝ)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
  have h2 : |∑ i, ∑ j, Int.fract (Q.q i j) * (x i : ℝ) * (x j : ℝ)| ≤
      (∑ i, |(x i : ℝ)|) * (∑ j, |(x j : ℝ)|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.fract_nonneg _),mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Int.fract_lt_one _).le
  have h3 := abs_add_three (Int.fract Q.c) (∑ i, Int.fract (Q.l i) * (x i : ℝ))
    (∑ i, ∑ j, Int.fract (Q.q i j) * (x i : ℝ) * (x j : ℝ))
  have e : (1 + ∑ i, |(x i : ℝ)|) ^ 2 =
      1 + 2 * (∑ i, |(x i : ℝ)|) + (∑ i, |(x i : ℝ)|) * (∑ j, |(x j : ℝ)|) := by ring
  rw [e]
  unfold quadFract
  linarith

end DX
end FourTerm
