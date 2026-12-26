module

public import FourTermBound.DVForecastTable

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable {J : Segment A b} {R : Drawn A} (h : RealSize p A.a)

variable (call : Call p C δ w t I f U) (hg : R.Good)
    (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

variable {z : ℝ}

namespace Smooth
variable (S : J.Smooth R z)

lemma product_bound {a a' l l' y v μ G Y L J' e m : ℝ} (hy : |y| ≤ G)
    (hv : |v| ≤ Y) (hm : |μ⁻¹| ≤ m) (hl : |l| ≤ L)
    (ha : |a'| ≤ J') (hd : |l-l'| ≤ L * e) :
    |y * (a*v) * l / μ - y * (a'*v) * l' / μ| ≤
      (G*Y*m*L) * (|a-a'| + J'*e) := by
  have hp := (abs_nonneg _).trans hy
  have hq := (abs_nonneg _).trans hv
  have hr := (abs_nonneg _).trans hm
  have ht := (abs_nonneg _).trans hl
  have hn := (abs_nonneg _).trans ha
  rw [show y * (a*v) * l / μ - y * (a'*v) * l' / μ =
    (y*v*μ⁻¹)*((a-a')*l+a'*(l-l')) by ring,abs_mul,mul_assoc (G*Y*m)]
  apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
  · rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hy hv (abs_nonneg _) hp) hm (abs_nonneg _) (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mul_add,mul_comm L |a-a'|,mul_left_comm L J']
  exact add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
    (mul_le_mul ha hd (abs_nonneg _) hn)

def priceFactor (b : ℝ) :=
  exp (b^3)*exp (b^12)*exp (b^6)*(exp (b^3)*exp (b^3)*exp (b^12))

include call hg in
lemma change (hm : exp (-(b^6)) ≤ A.μ) :
    |J.weight R h x - S.value h x| ≤ priceFactor b *
      (|(J.plane R).density (normalized I x) - S.spatial (normalized I x)| +
       (J.plane R).jac * exp (-(z^24))) := by
  have hp := (exp_pos _).trans_le hm
  have ht := inv_anti₀ (exp_pos _) hm
  rw [exp_neg,inv_inv] at ht
  have hi : |A.μ⁻¹| ≤ exp (b^6) := by rwa [abs_of_pos (inv_pos.mpr hp)]
  apply product_bound (base_cap call x A J.room)
    (R.D.massAt_cap J.paired h J.room _) hi (J.labels_cap R call hg x) (S.spatial_le _)
  exact (S.labels_close call x).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity)
      (one_le_exp (by positivity))) (exp_pos _).le)

end Smooth
end Segment
end DN
end FourTerm
