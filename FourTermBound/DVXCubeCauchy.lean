module

public import FourTermBound.DVXCubeEnergy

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

lemma root_four {x y : ℝ} (hx : 0 ≤ x) (h : x^4 ≤ y) : x ≤ Real.sqrt (Real.sqrt y) := by
  have e : (x^2)^2 = x^4 := by ring
  have h2 : x^2 ≤ Real.sqrt y := by
    rw [← Real.sqrt_sq (sq_nonneg x)]
    exact Real.sqrt_le_sqrt (e.trans_le h)
  rw [← Real.sqrt_sq hx]
  exact Real.sqrt_le_sqrt h2

section group
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The Fourier fourth moment of a function on a finite group. -/
def energy (C : Pairing G) (f : G → ℂ) : ℝ := ∑ ξ, ‖C.coeff f ξ‖^4

lemma energy_nonneg (C : Pairing G) (f : G → ℂ) : 0 ≤ energy C f :=
  sum_nonneg fun ξ _ => by positivity

lemma coeff_le_one (C : Pairing G) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (ξ : G) :
    ‖C.coeff f ξ‖ ≤ 1 := by
  unfold Pairing.coeff
  refine cavg.norm_le univ_nonempty fun x _ => ?_
  rw [norm_mul,RCLike.norm_conj,C.norm,mul_one]
  exact hf x

lemma power_le_one {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) : Pairing.power f ≤ 1 := by
  unfold Pairing.power
  exact avg.bound univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)

lemma energy_conj (C : Pairing G) (g : G → ℂ) :
    energy C (fun x => conj (g x)) = energy C g := by
  unfold energy
  rw [← Equiv.sum_comp (Equiv.neg G) (fun ξ => ‖C.coeff (fun x => conj (g x)) ξ‖^4)]
  refine sum_congr rfl fun ξ _ => ?_
  show ‖C.coeff (fun x => conj (g x)) (-ξ)‖^4 = ‖C.coeff g ξ‖^4
  rw [coeff_conj C g ξ,RCLike.norm_conj]

/-- The parallelogram sum of four bounded functions is controlled by the
Fourier fourth moment of the last one. -/
theorem square_last (C : Pairing G) {f₀ f₁ f₂ f₃ : G → ℂ} (h₀ : ∀ x, ‖f₀ x‖ ≤ 1)
    (h₁ : ∀ x, ‖f₁ x‖ ≤ 1) (h₂ : ∀ x, ‖f₂ x‖ ≤ 1) :
    ‖square f₀ f₁ f₂ f₃‖^4 ≤ (Fintype.card G : ℝ)^12 * energy C f₃ := by
  have hE0 : 0 ≤ energy C f₃ := energy_nonneg C f₃
  have h3 : ∀ ξ, ‖C.coeff f₃ ξ‖ ≤ Real.sqrt (Real.sqrt (energy C f₃)) := fun ξ =>
    root_four (norm_nonneg _)
      (single_le_sum (f := fun η => ‖C.coeff f₃ η‖^4) (fun η _ => by positivity) (mem_univ ξ))
  have hb := square_bound C f₀ f₁ f₂ f₃ (coeff_le_one C h₀) h3
  have hp : (Pairing.power f₁ + Pairing.power f₂)/2 ≤ 1 := by
    linarith only [power_le_one h₁,power_le_one h₂]
  have hr : 0 ≤ Real.sqrt (Real.sqrt (energy C f₃)) := Real.sqrt_nonneg _
  have h4 : ‖square f₀ f₁ f₂ f₃‖ ≤
      (Fintype.card G : ℝ)^3 * Real.sqrt (Real.sqrt (energy C f₃)) := by
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc Real.sqrt (Real.sqrt (energy C f₃)) * 1 *
          ((Pairing.power f₁ + Pairing.power f₂)/2)
        ≤ Real.sqrt (Real.sqrt (energy C f₃)) * 1 * 1 :=
          mul_le_mul_of_nonneg_left hp (by rw [mul_one]; exact hr)
      _ = Real.sqrt (Real.sqrt (energy C f₃)) := by ring
  have h44 : (Real.sqrt (Real.sqrt (energy C f₃)))^4 = energy C f₃ := by
    have e : (Real.sqrt (Real.sqrt (energy C f₃)))^4 =
        ((Real.sqrt (Real.sqrt (energy C f₃)))^2)^2 := by ring
    rw [e,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hE0]
  calc ‖square f₀ f₁ f₂ f₃‖^4
      ≤ ((Fintype.card G : ℝ)^3 * Real.sqrt (Real.sqrt (energy C f₃)))^4 :=
        pow_le_pow_left₀ (norm_nonneg _) h4 4
    _ = (Fintype.card G : ℝ)^12 * energy C f₃ := by
        rw [mul_pow,h44]
        ring

omit [Fintype G] in
lemma diff_le_one {u : G → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1) (k x : G) : ‖diff u k x‖ ≤ 1 := by
  rw [diff_apply,norm_mul,RCLike.norm_conj]
  exact (mul_le_mul (hu x) (hu (x + k)) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

lemma cubeSum_energy (C : Pairing G) (v : G → ℂ) :
    cubeSum v = (Fintype.card G : ℝ)^3 * ∑ k, energy C (diff v k) := by
  unfold cubeSum
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [square_energy C (diff v k),Complex.ofReal_re]
  rfl

/-- The 3-cube sum with one function on a face and another on the opposite
face, with the usual conjugations. -/
def pairSum (u v : G → ℂ) : ℂ :=
  ∑ k, square (diff u k) (fun x => conj (diff u k x)) (diff v k)
    (fun x => conj (diff v k x))

theorem pair_bound (C : Pairing G) {u v : G → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1)
    (hv : ∀ x, ‖v x‖ ≤ 1) :
    ‖pairSum u v‖^4 ≤ (Fintype.card G : ℝ)^12 * cubeSum v := by
  have hk : ∀ k, ‖square (diff u k) (fun x => conj (diff u k x)) (diff v k)
      (fun x => conj (diff v k x))‖^4 ≤ (Fintype.card G : ℝ)^12 * energy C (diff v k) := by
    intro k
    have h := square_last C (f₃ := fun x => conj (diff v k x)) (diff_le_one hu k)
      (fun x => (RCLike.norm_conj (diff u k x)).trans_le (diff_le_one hu k x))
      (diff_le_one hv k)
    rw [energy_conj] at h
    exact h
  have h2 := sum_fourth_le (univ : Finset G) (fun k => ‖square (diff u k)
    (fun x => conj (diff u k x)) (diff v k) (fun x => conj (diff v k x))‖)
  rw [card_univ] at h2
  calc ‖pairSum u v‖^4
      ≤ (∑ k, ‖square (diff u k) (fun x => conj (diff u k x)) (diff v k)
          (fun x => conj (diff v k x))‖)^4 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 4
    _ ≤ (Fintype.card G : ℝ)^3 * ∑ k, ‖square (diff u k) (fun x => conj (diff u k x))
          (diff v k) (fun x => conj (diff v k x))‖^4 := h2
    _ ≤ (Fintype.card G : ℝ)^3 * ∑ k, (Fintype.card G : ℝ)^12 * energy C (diff v k) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hk k) (by positivity)
    _ = (Fintype.card G : ℝ)^12 * cubeSum v := by
        rw [cubeSum_energy C v,← mul_sum]
        ring

omit [Fintype G] in
lemma face_term (u v : G → ℂ) (k x y z : G) :
    diff u k x * conj (diff u k y) * diff v k z * conj (diff v k (y + z - x)) =
    (u x * v (x + (z - x))) * conj (u y * v (y + (z - x))) *
      conj (u (x + k) * v (x + k + (z - x))) *
      (u (y + (x + k) - x) * v (y + (x + k) - x + (z - x))) := by
  have e1 : x + (z - x) = z := by abel
  have e2 : y + (z - x) = y + z - x := by abel
  have e3 : x + k + (z - x) = z + k := by abel
  have e4 : y + (x + k) - x = y + k := by abel
  have e5 : y + (x + k) - x + (z - x) = y + z - x + k := by abel
  rw [e5,e4,e3,e2,e1]
  simp only [diff_apply,map_mul,Complex.conj_conj]
  ring

lemma sum_shift4 (L : G → G → G → G → ℂ) :
    ∑ k, ∑ x, ∑ y, ∑ z, L (z - x) x y (x + k) = ∑ h, ∑ x, ∑ y, ∑ z, L h x y z := by
  have e1 : ∀ x y, ∑ k, ∑ z, L (z - x) x y (x + k) = ∑ w, ∑ h, L h x y w := by
    intro x y
    have ea : ∀ k, ∑ z, L (z - x) x y (x + k) = ∑ h, L h x y (x + k) := fun k =>
      Equiv.sum_comp (Equiv.subRight x) (fun h => L h x y (x + k))
    rw [sum_congr rfl (fun k _ => ea k)]
    exact Equiv.sum_comp (Equiv.addLeft x) (fun w => ∑ h, L h x y w)
  calc ∑ k, ∑ x, ∑ y, ∑ z, L (z - x) x y (x + k)
      = ∑ x, ∑ k, ∑ y, ∑ z, L (z - x) x y (x + k) := sum_comm
    _ = ∑ x, ∑ y, ∑ k, ∑ z, L (z - x) x y (x + k) := sum_congr rfl fun x _ => sum_comm
    _ = ∑ x, ∑ y, ∑ w, ∑ h, L h x y w :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => e1 x y
    _ = ∑ h, ∑ x, ∑ y, ∑ w, L h x y w := sum_out (fun x y w h => L h x y w)

/-- Splitting the cube along another direction: the sum over the shift of the
parallelogram sums of `x ↦ u x * v (x + h)` is the two-function cube sum. -/
theorem face_swap (u v : G → ℂ) :
    ∑ h, square (fun x => u x * v (x + h)) (fun x => conj (u x * v (x + h)))
      (fun x => conj (u x * v (x + h))) (fun x => u x * v (x + h)) = pairSum u v := by
  have hs := sum_shift4 (fun h x y z => (u x * v (x + h)) * conj (u y * v (y + h)) *
    conj (u z * v (z + h)) * (u (y + z - x) * v (y + z - x + h)))
  unfold pairSum square
  exact hs.symm.trans (sum_congr rfl fun k _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun y _ => sum_congr rfl fun z _ => (face_term u v k x y z).symm)

/-- The general 3-cube sum of eight functions on a finite group: the `p` on
one face and the `q` on the opposite face. -/
def eightSum (p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : G → ℂ) : ℂ :=
  ∑ h, square (fun x => p₀ x * q₀ (x + h)) (fun x => p₁ x * q₁ (x + h))
    (fun x => p₂ x * q₂ (x + h)) (fun x => p₃ x * q₃ (x + h))

omit [Fintype G] in
lemma prod_le_one' {a c : G → ℂ} (ha : ∀ x, ‖a x‖ ≤ 1) (hc : ∀ x, ‖c x‖ ≤ 1) (h x : G) :
    ‖a x * c (x + h)‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul (ha x) (hc (x + h)) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- A Cauchy-Schwarz bound in two Fourier steps: the 3-cube sum of eight
bounded functions is controlled by the 3-cube sum of the last one alone. -/
theorem eight_bound (C : Pairing G) {p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : G → ℂ}
    (hp₀ : ∀ x, ‖p₀ x‖ ≤ 1) (hp₁ : ∀ x, ‖p₁ x‖ ≤ 1) (hp₂ : ∀ x, ‖p₂ x‖ ≤ 1)
    (hp₃ : ∀ x, ‖p₃ x‖ ≤ 1) (hq₀ : ∀ x, ‖q₀ x‖ ≤ 1) (hq₁ : ∀ x, ‖q₁ x‖ ≤ 1)
    (hq₂ : ∀ x, ‖q₂ x‖ ≤ 1) (hq₃ : ∀ x, ‖q₃ x‖ ≤ 1) :
    ‖eightSum p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃‖^16 ≤ (Fintype.card G : ℝ)^60 * cubeSum q₃ := by
  have hh : ∀ h, ‖square (fun x => p₀ x * q₀ (x + h)) (fun x => p₁ x * q₁ (x + h))
      (fun x => p₂ x * q₂ (x + h)) (fun x => p₃ x * q₃ (x + h))‖^4 ≤
      (Fintype.card G : ℝ)^12 * energy C (fun x => p₃ x * q₃ (x + h)) := fun h =>
    square_last C (prod_le_one' hp₀ hq₀ h) (prod_le_one' hp₁ hq₁ h) (prod_le_one' hp₂ hq₂ h)
  have hfs : ∑ h, (((Fintype.card G : ℝ)^3 * energy C (fun x => p₃ x * q₃ (x + h)) : ℝ) : ℂ) =
      pairSum p₃ q₃ :=
    (sum_congr rfl fun h _ => (square_energy C (fun x => p₃ x * q₃ (x + h))).symm).trans
      (face_swap p₃ q₃)
  have hre : ∑ h, (Fintype.card G : ℝ)^3 * energy C (fun x => p₃ x * q₃ (x + h)) =
      (pairSum p₃ q₃).re := by
    rw [← hfs,← Complex.ofReal_sum,Complex.ofReal_re]
  have h2 := sum_fourth_le (univ : Finset G) (fun h => ‖square (fun x => p₀ x * q₀ (x + h))
    (fun x => p₁ x * q₁ (x + h)) (fun x => p₂ x * q₂ (x + h)) (fun x => p₃ x * q₃ (x + h))‖)
  rw [card_univ] at h2
  have h4 : ‖eightSum p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃‖^4 ≤
      (Fintype.card G : ℝ)^12 * ‖pairSum p₃ q₃‖ := by
    calc ‖eightSum p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃‖^4
        ≤ (∑ h, ‖square (fun x => p₀ x * q₀ (x + h)) (fun x => p₁ x * q₁ (x + h))
            (fun x => p₂ x * q₂ (x + h)) (fun x => p₃ x * q₃ (x + h))‖)^4 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 4
      _ ≤ (Fintype.card G : ℝ)^3 * ∑ h, ‖square (fun x => p₀ x * q₀ (x + h))
            (fun x => p₁ x * q₁ (x + h)) (fun x => p₂ x * q₂ (x + h))
            (fun x => p₃ x * q₃ (x + h))‖^4 := h2
      _ ≤ (Fintype.card G : ℝ)^3 * ∑ h, (Fintype.card G : ℝ)^12 *
            energy C (fun x => p₃ x * q₃ (x + h)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => hh h) (by positivity)
      _ = (Fintype.card G : ℝ)^12 * ∑ h, (Fintype.card G : ℝ)^3 *
            energy C (fun x => p₃ x * q₃ (x + h)) := by
          rw [← mul_sum,← mul_sum]
          ring
      _ = (Fintype.card G : ℝ)^12 * (pairSum p₃ q₃).re := by rw [hre]
      _ ≤ (Fintype.card G : ℝ)^12 * ‖pairSum p₃ q₃‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)
  calc ‖eightSum p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃‖^16
      = (‖eightSum p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃‖^4)^4 := by ring
    _ ≤ ((Fintype.card G : ℝ)^12 * ‖pairSum p₃ q₃‖)^4 :=
        pow_le_pow_left₀ (by positivity) h4 4
    _ = (Fintype.card G : ℝ)^48 * ‖pairSum p₃ q₃‖^4 := by ring
    _ ≤ (Fintype.card G : ℝ)^48 * ((Fintype.card G : ℝ)^12 * cubeSum q₃) :=
        mul_le_mul_of_nonneg_left (pair_bound C hp₃ hq₃) (by positivity)
    _ = (Fintype.card G : ℝ)^60 * cubeSum q₃ := by ring

end group

end DX
end FourTerm
