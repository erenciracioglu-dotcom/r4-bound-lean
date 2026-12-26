module

public import FourTermBound.DVWalk

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

variable {I : Box} {m : ℕ} {f : Pt I.n → ℂ} {i : Fin I.n} {θ η ε : ℝ}

theorem almost_period (hf : ∀ x, ‖f x‖ ≤ 1) (hb : η ≤ ‖cavg I.sites f‖)
    (he : ∀ x ∈ I.sites, ‖f (x+m • axis i) - f x*wave θ‖ ≤ ε) :
    4*|residual θ| * η ≤ ε + 2*m/(I.H i:ℝ) := by
  apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right (wave.lower _) (norm_nonneg _))
  rw [← norm_mul,sub_one_mul,mul_comm]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (cavg I.sites (fun x => f (x+m • axis i))) _).trans
  apply add_le_add _ (I.move_shift i m f hf)
  rw [norm_sub_rev,← cavg.mul_right]
  exact cavg.dist I.present he

lemma repeated_error {q : ℤ} (hq : q ≠ 0) {L : Pt n → ℝ} {s : Pt n} {f : Pt n → ℂ}
    (hL : Affine L) (hf : ∀ x, ‖f x‖ ≤ 1) {B : ℝ}
    (he : ∀ y, ‖f (y+s) - f y*wave (L y)‖ ≤ B)
    (x : Pt n) (ha : ∀ m : ℕ, m ≤ 2*q.natAbs → |residual (q*(L (x+m • s)-θ))| ≤ ε) :
    ‖f (x+(2*q.natAbs) • s) - f x * wave (((2*q.natAbs:ℕ):ℝ)*θ)‖ ≤
      ((2*q.natAbs:ℕ):ℝ)*B + 8*(2*ε) := by
  have h₀ := ha 0 (Nat.zero_le _)
  rw [zero_smul,add_zero] at h₀
  have h₁ := walk_phase hq hL x s h₀ (ha _ (Nat.sub_le _ 1))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (f x * wave
    (∑ i ∈ range (2*q.natAbs), L (x+i • s))) _).trans
  apply add_le_add (walk he x _)
  rw [← mul_sub,norm_mul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (hf _))
  exact (wave_residual _ _).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))

end DJ
end FourTerm
