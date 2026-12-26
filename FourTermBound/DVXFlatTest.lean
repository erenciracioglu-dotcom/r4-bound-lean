module

public import FourTermBound.DVXModeLip

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open Grid DJ
open scoped ComplexConjugate

variable {d : ℕ}

/-- The law with no horizontal coordinates. -/
def flatLaw (d : ℕ) : Law 0 d where
  Ω := fun _ _ _ => 0
  alternating := fun x j => by simp

/-- A periodic real function with values between -1 and 1, moved into the
unit interval, as a test with no horizontal and `d` central coordinates. -/
def flatTest (φ : Vec d → ℝ) (hcap : ∀ z, |φ z| ≤ 1)
    (hper : ∀ z (p : Pt d), φ (z + asReal p) = φ z) : Test 0 d where
  G := flatLaw d
  F := fun _ z => (1 + φ z) / 2
  cap := fun _ z => by
    have h := abs_le.mp (hcap z)
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  invariant := fun x z b c => by
    have e : (flatLaw d).cross x (asReal b) = 0 := by
      funext j
      simp [Law.cross]
    show (1 + φ (z + asReal c + (flatLaw d).cross x (asReal b))) / 2 = (1 + φ z) / 2
    rw [e,add_zero,hper]

lemma flat_data {φ : Vec d → ℝ} (hcap : ∀ z, |φ z| ≤ 1)
    (hper : ∀ z (p : Pt d), φ (z + asReal p) = φ z) {Λ B : ℝ}
    (hφ : ∀ z w r, 0 ≤ r → Bounded (z - w) r → |φ z - φ w| ≤ Λ * r)
    (hB : 10 ≤ B) (hd : (d:ℝ) ≤ B) (hΛ : Λ ≤ 2 * exp B) :
    Data (flatTest φ hcap hper) B where
  large := hB
  horiz := by
    show ((0:ℕ):ℝ) ≤ B
    rw [Nat.cast_zero]
    linarith only [hB]
  central := hd
  coeff := fun _ j _ => j.elim0
  lip := fun _ _ z w r hr _ _ _ _ _ hzw => by
    show |(1 + φ z) / 2 - (1 + φ w) / 2| ≤ exp B * r
    have h1 := hφ z w r hr hzw
    have e : (1 + φ z) / 2 - (1 + φ w) / 2 = (φ z - φ w) / 2 := by ring
    rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
    calc |φ z - φ w| ≤ Λ * r := h1
      _ ≤ 2 * exp B * r := mul_le_mul_of_nonneg_right hΛ hr
      _ = exp B * r * 2 := by ring

/-- A periodic Lipschitz real function with values between -1 and 1 is
uniformly close to a trigonometric polynomial with a counted number of
terms. -/
theorem flat_trig {φ : Vec d → ℝ} (hcap : ∀ z, |φ z| ≤ 1)
    (hper : ∀ z (p : Pt d), φ (z + asReal p) = φ z) {Λ B E : ℝ}
    (hφ : ∀ z w r, 0 ≤ r → Bounded (z - w) r → |φ z - φ w| ≤ Λ * r)
    (hB : 100 ≤ B) (hd : (d:ℝ) ≤ B) (hΛ : Λ ≤ 2 * exp B) (hE : B ≤ E) :
    ∃ (rows : Finset (Pt d)) (c : Pt d → ℂ), (∀ u ∈ rows, ‖c u‖ ≤ 1) ∧
      (rows.card : ℝ) ≤ exp (14*B*E) ∧
      ∀ z, ‖((φ z : ℝ) : ℂ) - (∑ u ∈ rows, 2 * c u * wave (rowValue u z) - 1)‖ ≤
        2 * exp (-E) := by
  have hE100 : (100:ℝ) ≤ E := hB.trans hE
  have hE0 : 0 ≤ E := by linarith only [hE100]
  have hs : 7*E ≤ E^5 := by
    have h4 : (100:ℝ)^4 ≤ E^4 := pow_le_pow_left₀ (by norm_num) hE100 4
    have h7 : (7:ℝ) ≤ E^4 := le_trans (by norm_num) h4
    calc 7*E ≤ E^4 * E := mul_le_mul_of_nonneg_right h7 hE0
      _ = E^5 := by ring
  obtain ⟨rows,T,hmode,hcount,happ⟩ := sharp_expansion (F := flatTest φ hcap hper) hB
    (flat_data hcap hper hφ (le_trans (by norm_num) hB) hd hΛ) hE hE hs
  refine ⟨rows,fun u => T u 0,fun u hu => (hmode u hu).cap 0,hcount,fun z => ?_⟩
  have h1 : ‖(((1 + φ z) / 2 : ℝ) : ℂ) - ∑ u ∈ rows, T u 0 * wave (rowValue u z)‖ ≤
      exp (-E) := happ 0 z
  have e2 : ∑ u ∈ rows, 2 * T u 0 * wave (rowValue u z) =
      2 * ∑ u ∈ rows, T u 0 * wave (rowValue u z) := by
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by ring
  have e : ((φ z : ℝ) : ℂ) - (∑ u ∈ rows, 2 * T u 0 * wave (rowValue u z) - 1) =
      2 * ((((1 + φ z) / 2 : ℝ) : ℂ) - ∑ u ∈ rows, T u 0 * wave (rowValue u z)) := by
    rw [e2]
    push_cast
    ring
  rw [e,norm_mul]
  have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

end DX
end FourTerm
