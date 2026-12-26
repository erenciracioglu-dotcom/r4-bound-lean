module

public import FourTermBound.DVRealExpansion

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

namespace LiftLaw
open DP
open scoped ComplexConjugate
variable {r s : ℝ} {τ : Pt I.n → ℂ}

variable {g g₁ g₂ : Pt I.n → ℂ} {l₁ l₂ : ℝ}

variable (X : Scalar A b (fun x => (g x).re)) (Y : Scalar A b (fun x => (g x).im))

def pairModel (X : Scalar A b (fun x => (g x).re)) (Y : Scalar A b (fun x => (g x).im))
    (x : Pt I.n) := realModel X x + Complex.I*realModel Y x

lemma complex_decomposition (x : Pt I.n) :
    g x - pairModel X Y x =
      (↑((g x).re-sumAt (rate b) X.g x):ℂ) +
      Complex.I*(↑((g x).im-sumAt (rate b) Y.g x):ℂ) := by
  rw [pairModel,realModel,realModel,Complex.ofReal_sub,Complex.ofReal_sub]
  linear_combination -(Complex.re_add_im (g x))

lemma complex_mixture (hb : 100 ≤ b) :
    Mixture A (b^10000) (exp (b^10000)) (pairModel X Y) :=
  (real_expansion X hb).pair (real_expansion Y hb) _ Complex.norm_I (pair_price hb)

lemma complex_ambient (hb : 100 ≤ b) (ht : Twist A b τ) :
    ‖cavg I.sites (fun x => τ x * (g x - pairModel X Y x))‖ ≤ exp (-(b^2)) := by
  have he (x) : τ x * (g x - pairModel X Y x) =
      τ x*↑((g x).re-sumAt (rate b) X.g x) +
      Complex.I*(τ x*↑((g x).im-sumAt (rate b) Y.g x)) := by
    rw [complex_decomposition,mul_add,mul_left_comm (τ x) Complex.I]
  simp_rw [he]
  rw [cavg.add,cavg.mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (add_le_add (scalar_ambient X hb ht) (scalar_ambient Y hb ht)).trans
    (sum_errors hb (by decide) (by decide))

lemma complex_slice (Q : Drawn A) (V : Progressions A.total) :
    ‖cavg V.support (fun z => g (Q.R.site z)-pairModel X Y (Q.R.site z))‖ ≤
      |avg V.support (fun z => (g (Q.R.site z)).re - sumAt (rate b) X.g (Q.R.site z))| +
      |avg V.support (fun z => (g (Q.R.site z)).im - sumAt (rate b) Y.g (Q.R.site z))| := by
  simp only [complex_decomposition,cavg.add,cavg.mul,cavg.cast]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]

end LiftLaw
end DN
end FourTerm
