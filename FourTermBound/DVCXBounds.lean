module

public import FourTermBound.DVCXNormal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
variable {m n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : ι → Fin m → Vec m → ℝ} {p : Fin m → Vec m → ℝ} {z u : ℝ}

namespace Projection
variable (S : Projection G p z)

lemma bounded_ratio {a q : ℝ} (hu : 0 < u) (ha : a^2 ≤ q) :
    |a/(u^2 + q)| ≤ 1/u := by
  have hq : 0 ≤ q := (sq_nonneg _).trans ha
  have ht : 0 < u^2 + q := by positivity
  rw [abs_div,abs_of_pos ht,div_le_div_iff₀ ht hu]
  nlinarith only [sq_nonneg (|a|-u),sq_abs a,ha,ht]

lemma v_size (hu : 0 < u) (k : Fin m) (x : Vec m) :
    |S.v u k x| ≤ 1/u := bounded_ratio hu (S.w_sq k x)

lemma v_target (u : ℝ) (x : Vec m) :
    ∑ k, S.v u k x * p k x = S.q x / (u^2+S.q x) := by
  simp only [v,q,div_mul_eq_mul_div,← sum_div]
  simp_rw [mul_comm (S.w _ x) (p _ x)]

lemma v_rest (hu : 0 < u) (i : ι) (x : Vec m) :
    |∑ k, S.v u k x * G i k x| ≤ z/u := by
  have he : (∑ k, S.v u k x * G i k x) = z * (z*S.c i x / (u^2+S.q x)) := by
    simp only [v,div_mul_eq_mul_div,← sum_div]
    simp_rw [mul_comm (S.w _ x) (G i _ x)]
    rw [S.normal,sq,mul_assoc,← mul_div_assoc]
  rw [he,abs_mul,abs_of_pos S.reg]
  simpa only [← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (bounded_ratio hu (S.c_sq i x)) S.reg.le

end Projection
end CX
end FourTerm
