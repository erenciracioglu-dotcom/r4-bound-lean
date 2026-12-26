module

public import FourTermBound.DVWave

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
variable {θ X : ℝ} {L p : ℕ}

lemma unwrap (h : ∀ t : ℕ, t ≤ L → |residual (t*θ)| ≤ 1/8) :
    residual (L*θ) = (L:ℝ)*residual θ := by
  induction L with
  | zero =>
    have he : nearest 0 = 0 := nearest_eq (by norm_num)
    simp [residual,he]
  | succ L ih =>
    have h₁ : |residual θ| ≤ 1/8 := by simpa using h 1 (by omega)
    have h₂ := h L (by omega)
    have he : nearest ((L+1:ℝ)*θ) = nearest (L*θ) + nearest θ := by
      apply nearest_eq
      rw [Int.cast_add,show (L+1:ℝ)*θ - ((nearest (L*θ):ℝ) + nearest θ) =
        residual (L*θ) + residual θ by unfold residual; ring]
      apply (abs_add_le _ _).trans_lt
      linarith only [h₁,h₂]
    have hh := ih (fun t ht => h t (by omega))
    unfold residual at hh ⊢
    rw [Nat.cast_succ,he,Int.cast_add]
    linarith only [hh]

lemma amplify (hp : 0 < p) (hx : 2*p ≤ X)
    (h : ∀ m : ℕ, p ∣ m → (m:ℝ) ≤ X → |residual (m*θ)| ≤ 1/8) :
    ∃ b : ℤ, |θ - (b:ℝ)/p| * X ≤ 1 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hx' : 0 ≤ X := by linarith
  let L := ⌊X / p⌋₊
  have ht (t : ℕ) (hl : t ≤ L) : |residual (t*(p*θ))| ≤ 1/8 := by
    rw [← mul_assoc,← Nat.cast_mul]
    apply h (t*p) (dvd_mul_left _ _)
    rw [Nat.cast_mul,← le_div_iff₀ hp']
    exact (Nat.cast_le.mpr hl).trans (Nat.floor_le (by positivity))
  have hL := ht L le_rfl
  rw [unwrap ht,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hL
  have hh : X/p ≤ 2*L := by
    have he : X/p < (L:ℝ)+1 := Nat.lt_floor_add_one _
    have hh : 2 ≤ X/p := (le_div_iff₀ hp').mpr hx
    linarith
  use nearest (p*θ)
  rw [show θ - (nearest (p*θ):ℝ)/p = residual (p*θ)/p by unfold residual; field_simp,
    abs_div,abs_of_pos hp',div_mul_eq_mul_div,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg (residual (p*θ))),hL]

end DK
end FourTerm
