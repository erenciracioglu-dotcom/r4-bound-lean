module

public import FourTermBound.DVNormal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace Smoothing

/-- The block of variables, exact integer outputs and the test under central translation. -/
structure Sample (α : Type) (a k : ℕ) where
  sites : Finset α
  present : sites.Nonempty
  P : α → Pt a
  φ : α → Vec k → ℝ

variable {α : Type} {a k : ℕ} {S : Vec a} {r η : ℝ} {q : ℕ}
    {A : Fin k → Vec a} {D : Sample α a k}

def action (A : Fin k → Vec a) (h : Pt a) : Vec k := fun j => ∑ i, A j i * h i

def profile (D : Sample α a k) (M : ℝ) (z : Pt a) (Z : Vec k) :=
  M * avg D.sites (fun u => if D.P u = z then D.φ u Z else 0)

/-- DJ (1) on a specified set of shifts. The same modulus and matrix work at all translations. -/
def ShiftEstimate (D : Sample α a k) (M : ℝ) (S : Vec a) (r : ℝ) (q : ℕ)
    (A : Fin k → Vec a) (η : ℝ) : Prop :=
  ∀ (z : Pt a) (Z : Vec k) (h : Pt a), h ∈ boxShifts S r q →
    |profile D M (z+h) (Z+action A h) - profile D M z Z| ≤ η

lemma ShiftEstimate.shrink {M m : ℝ} (h : ShiftEstimate D M S r q A η)
    (hm : 0 ≤ m) (hM : m ≤ M) : ShiftEstimate D m S r q A η := by
  intro z Z e he
  have hs := h z Z e he
  unfold profile at hs ⊢
  rw [← mul_sub,abs_mul,abs_of_nonneg hm]
  rw [← mul_sub,abs_mul,abs_of_nonneg (hm.trans hM)] at hs
  exact (mul_le_mul_of_nonneg_right hM (abs_nonneg _)).trans hs

def summand (D : Sample α a k) (S : Vec a) (r : ℝ) (q : ℕ) (A : Fin k → Vec a)
    (z : Pt a) (Z : Vec k) (u : α) : ℝ :=
  if Matches q (D.P u) z then
    mask S r (D.P u-z) * D.φ u (Z+action A (D.P u-z)) else 0

lemma collapse (D : Sample α a k) (hs : ∀ i, 0 < S i) (hr : 0 < r)
    (q : ℕ) (A : Fin k → Vec a) (z : Pt a) (Z : Vec k) (u : α) :
    (∑ h ∈ boxShifts S r q, mask S r h *
      (if D.P u = z+h then D.φ u (Z+action A h) else 0)) = summand D S r q A z Z u := by
  have e (h : Pt a) : D.P u = z+h ↔ D.P u-z = h := by
    rw [sub_eq_iff_eq_add,add_comm h]
  simp only [e,mul_ite,mul_zero,Finset.sum_ite_eq,summand]
  by_cases hm : mask S r (D.P u-z) = 0
  · simp [hm]
  · simp only [mask_region hs hr hm]

lemma weighted_profile (D : Sample α a k) (hs : ∀ i, 0 < S i) (hr : 0 < r)
    (q : ℕ) (A : Fin k → Vec a) (z : Pt a) (Z : Vec k) :
    (∑ h ∈ boxShifts S r q, mask S r h *
      profile D (massFactor S) (z+h) (Z+action A h)) =
    massFactor S * avg D.sites (summand D S r q A z Z) := by
  unfold profile
  simp only [mul_left_comm (mask S r _) (massFactor S),← mul_sum]
  congr 1
  simp only [← avg.mul,avg.commute_sum]
  exact avg.congr fun u _ => collapse D hs hr q A z Z u

lemma weighted_error (hs : ∀ i, 0 < S i) (hr : 0 < r) (hq : 0 < q)
    (f : Pt a → ℝ) (x : ℝ) (h : ∀ j ∈ boxShifts S r q, |f j - x| ≤ η) :
    |(∑ j ∈ boxShifts S r q, mask S r j * f j) / normal S r q - x| ≤ η := by
  have h₀ := normal_pos hs hr hq
  rw [div_sub' h₀.ne',abs_div,abs_of_pos h₀,div_le_iff₀ h₀]
  unfold normal
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  have hn : 0 ≤ mask S r j := (shape_range hr _).1
  rw [← mul_sub,abs_mul,abs_of_nonneg hn,mul_comm η]
  exact mul_le_mul_of_nonneg_left (h j hj) hn

/-- The weighted formula of DU (5), with no loss from the number of big axes. -/
theorem smooth (hs : ∀ i, 0 < S i) (hr : 0 < r) (hq : 0 < q)
    (h : ShiftEstimate D (massFactor S) S r q A η) (z : Pt a) (Z : Vec k) :
    |cost S r q * avg D.sites (summand D S r q A z Z) -
      profile D (massFactor S) z Z| ≤ η := by
  have hh := weighted_error hs hr hq
    (fun j => profile D (massFactor S) (z+j) (Z+action A j)) _ (h z Z)
  rw [weighted_profile D hs hr q A z Z] at hh
  rwa [cost,div_mul_eq_mul_div]

end Smoothing
end FourTerm
