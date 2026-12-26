module

public import FourTermBound.DVDCMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
  {q : ℕ} {c b u v t L : ℝ} {f g : α → ℝ}

lemma pivot_point (he : Even q) (hc : 1 ≤ c) (ht : 0 < t)
    (hu : 0 ≤ u) (hu' : u ≤ c^q) (v : ℝ) :
    q * (u*|v|/(c*t)) ≤ (q-1:ℝ)*u + (v/t)^q := by
  have hp : 0 < c := by linarith only [hc]
  have hh := one_add_mul_le_pow (show -2 ≤ |v|/(c*t)-1 by
    linarith only [show 0 ≤ |v|/(c*t) by positivity]) q
  rw [add_sub_cancel] at hh
  have ha := mul_le_mul_of_nonneg_right hu' (show 0 ≤ (|v|/(c*t))^q by positivity)
  rw [← mul_pow,show c*(|v|/(c*t)) = |v|/t by field_simp,
    show (|v|/t)^q = (v/t)^q by rw [div_pow,he.pow_abs,div_pow]] at ha
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hh hu,ha]

lemma pivot (hq : 0 < q) (he : Even q) (hc : 1 ≤ c) (ht : 0 < t)
    (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ c^q) (ha : av f ≤ c)
    (hg : av (fun x => (g x)^q) ≤ t^q) :
    |av (fun x => f x*g x)| ≤ c^2*t := by
  have hp : 0 < c := by linarith only [hc]
  have hy := av_mono (fun x => pivot_point he hc ht (hf x) (hf' x) (g x))
  simp only [div_pow] at hy
  simp only [div_eq_mul_inv,av_add,av_mul,av_right] at hy
  have h₁ : av (fun x => g x ^ q) * (t^q)⁻¹ ≤ 1 :=
    by rw [← div_eq_mul_inv,div_le_one (by positivity)]; exact hg
  have h₂ : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have h₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ (q:ℝ)-1 by linarith only [h₂])
  have hv : av (fun x => f x * |g x|) * (c*t)⁻¹ ≤ c := by
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by positivity)
    linarith only [hy,h₁,h₃,hc]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hv
  apply (av_abs _).trans
  simp only [abs_mul,abs_of_nonneg (hf _)]
  linarith only [hv]

end DC
end FourTerm
