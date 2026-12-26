module

public import FourTermBound.DVXSquareEnergy

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG

lemma sum_sq_le {ι : Type} (s : Finset ι) (r : ι → ℝ) :
    (∑ i ∈ s, r i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, r i^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s r (fun _ => (1:ℝ))
  have e1 : ∑ i ∈ s, r i * (1:ℝ) = ∑ i ∈ s, r i := sum_congr rfl fun i _ => mul_one _
  have e2 : ∑ _i ∈ s, (1:ℝ)^2 = (s.card : ℝ) := by
    rw [one_pow,sum_const,nsmul_eq_mul,mul_one]
  rw [e1,e2,mul_comm] at h
  exact h

lemma sum_fourth_le {ι : Type} (s : Finset ι) (r : ι → ℝ) :
    (∑ i ∈ s, r i)^4 ≤ (s.card : ℝ)^3 * ∑ i ∈ s, r i^4 := by
  have h1 := sum_sq_le s r
  have h2 : (∑ i ∈ s, r i^2)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, r i^4 := by
    have h := sum_sq_le s (fun i => r i^2)
    have e : ∑ i ∈ s, (r i^2)^2 = ∑ i ∈ s, r i^4 := sum_congr rfl fun i _ => by ring
    exact h.trans_eq (congrArg (fun x => (s.card : ℝ) * x) e)
  calc (∑ i ∈ s, r i)^4 = ((∑ i ∈ s, r i)^2)^2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, r i^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (s.card : ℝ)^2 * (∑ i ∈ s, r i^2)^2 := by ring
    _ ≤ (s.card : ℝ)^2 * ((s.card : ℝ) * ∑ i ∈ s, r i^4) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (s.card : ℝ)^3 * ∑ i ∈ s, r i^4 := by ring

section group
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The fourth power of a sum over a finite group is at most the size of the
group times the parallelogram sum with two conjugated corners. -/
theorem group_fourth (C : Pairing G) (f : G → ℂ) :
    ‖∑ x, f x‖^4 ≤ (Fintype.card G : ℝ) *
      (square f (fun x => conj (f x)) (fun x => conj (f x)) f).re := by
  have hN' : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he := square_energy C f
  have hc0 : C.coeff f 0 = (∑ x, f x) / (Fintype.card G : ℂ) := by
    rw [coeff_eq]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [C.symm,C.zero,map_one,mul_one]
  have hsum : ∑ x, f x = (Fintype.card G : ℂ) * C.coeff f 0 := by
    rw [hc0,mul_div_assoc',mul_div_cancel_left₀ _ hN']
  have h0 : ‖C.coeff f 0‖^4 ≤ ∑ ξ, ‖C.coeff f ξ‖^4 :=
    single_le_sum (f := fun ξ => ‖C.coeff f ξ‖^4) (fun ξ _ => by positivity) (mem_univ 0)
  rw [he,Complex.ofReal_re,hsum,norm_mul,Complex.norm_natCast,mul_pow]
  calc (Fintype.card G : ℝ)^4 * ‖C.coeff f 0‖^4
      ≤ (Fintype.card G : ℝ)^4 * ∑ ξ, ‖C.coeff f ξ‖^4 :=
        mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = (Fintype.card G : ℝ) *
        ((Fintype.card G : ℝ)^3 * ∑ ξ, ‖C.coeff f ξ‖^4) := by ring

/-- The multiplicative derivative of a function on a group. -/
def diff (f : G → ℂ) (h x : G) : ℂ := f x * conj (f (x + h))

omit [Fintype G] in
lemma diff_apply (f : G → ℂ) (h x : G) : diff f h x = f x * conj (f (x + h)) := rfl

lemma sum_diff (f : G → ℂ) :
    ∑ h, ∑ x, diff f h x = (((‖∑ x, f x‖)^2 : ℝ) : ℂ) := by
  have h1 : ∀ x, ∑ h, diff f h x = f x * conj (∑ y, f y) := by
    intro x
    have e : ∑ h, conj (f (x + h)) = ∑ y, conj (f y) :=
      Equiv.sum_comp (Equiv.addLeft x) (fun y => conj (f y))
    simp only [diff_apply]
    rw [← mul_sum,e,map_sum]
  rw [sum_comm,sum_congr rfl (fun x _ => h1 x),← sum_mul,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- The sum of a function over the 3-cubes of a finite group, with the usual
conjugations, written as a sum of parallelogram sums of derivatives. -/
def cubeSum (f : G → ℂ) : ℝ :=
  ∑ h, (square (diff f h) (fun x => conj (diff f h x))
    (fun x => conj (diff f h x)) (diff f h)).re

/-- The eighth power of a sum over a finite group is at most the fourth power
of the size of the group times the 3-cube sum. -/
theorem group_eighth (C : Pairing G) (f : G → ℂ) :
    ‖∑ x, f x‖^8 ≤ (Fintype.card G : ℝ)^4 * cubeSum f := by
  have hs := sum_diff f
  have hn : ‖∑ h, ∑ x, diff f h x‖ = ‖∑ x, f x‖^2 := by
    rw [hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h1 : ‖∑ x, f x‖^2 ≤ ∑ h : G, ‖∑ x, diff f h x‖ := by
    rw [← hn]
    exact norm_sum_le _ _
  have h2 := sum_fourth_le (univ : Finset G) (fun h => ‖∑ x, diff f h x‖)
  rw [card_univ] at h2
  have h3 : ∑ h : G, ‖∑ x, diff f h x‖^4 ≤ (Fintype.card G : ℝ) * cubeSum f := by
    rw [cubeSum,mul_sum]
    exact sum_le_sum fun h _ => group_fourth C (diff f h)
  calc ‖∑ x, f x‖^8 = (‖∑ x, f x‖^2)^4 := by ring
    _ ≤ (∑ h : G, ‖∑ x, diff f h x‖)^4 := pow_le_pow_left₀ (sq_nonneg _) h1 4
    _ ≤ (Fintype.card G : ℝ)^3 * ∑ h : G, ‖∑ x, diff f h x‖^4 := h2
    _ ≤ (Fintype.card G : ℝ)^3 * ((Fintype.card G : ℝ) * cubeSum f) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (Fintype.card G : ℝ)^4 * cubeSum f := by ring

end group

end DX
end FourTerm
