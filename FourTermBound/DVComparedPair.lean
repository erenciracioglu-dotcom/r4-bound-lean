module

public import FourTermBound.DVWeightTests
public import FourTermBound.DVTwistTransfer
public import FourTermBound.DVPairModel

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

namespace ScalarWeight
variable {K K₀ K₁ K₂ : Pt I.n → ℂ} {ε : ℝ}

variable {V : Progressions A.total} {Q : Drawn A}

variable {a₀ : Pt I.n → ℝ} (D : Scalar A (b^2) a₀)
variable (X : Scalar A (b^2) (fun x => (g x).re)) (Y : Scalar A (b^2) (fun x => (g x).im))

lemma Approx.residual (hk : Approx A b K) (hb : 100 ≤ b) :
    ‖siteMean I K (fun x => (↑(a₀ x-sumAt (rate (b^2)) D.g x):ℂ))‖ ≤ exp (-(b^8)) := by
  have he (x) : a₀ x - sumAt (rate (b^2)) D.g x = D.H x+D.R x := by
    linarith only [D.spec x]
  simp only [siteMean,he,Complex.ofReal_add,mul_add,cavg.add]
  exact (norm_add_le _ _).trans ((add_le_add (hk.smooth D hb) (hk.tail D hb)).trans
    (sum_errors hb (by decide) (by decide)))

lemma Approx.pair (hk : Approx A b K) (hb : 100 ≤ b) :
    ‖siteMean I K (fun x => g x - pairModel X Y x)‖ ≤ exp (-(b^7)) := by
  have he (x) : K x*(g x - pairModel X Y x) =
      K x*↑((g x).re-sumAt (rate (b^2)) X.g x) +
      Complex.I*(K x*↑((g x).im-sumAt (rate (b^2)) Y.g x)) := by
    rw [complex_decomposition,mul_add,mul_left_comm (K x) Complex.I]
  simp only [siteMean,he,cavg.add,cavg.mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (add_le_add (hk.residual X hb) (hk.residual Y hb)).trans
    (sum_errors hb (by decide) (by decide))

lemma sample_sub (Q : Drawn A) (V : Progressions A.total) (g f : Pt I.n → ℂ) :
    sampleMean Q V (fun x => g x - f x) = sampleMean Q V g - sampleMean Q V f :=
  cavg.sub _ _ _

lemma site_sub (K g f : Pt I.n → ℂ) :
    siteMean I K (fun x => g x - f x) = siteMean I K g - siteMean I K f := by
  simp only [siteMean,mul_sub,cavg.sub]

theorem compare_pair (hb : 100 ≤ b) (hk : Approx A b K) (hd : Direct Q V b K) :
    ‖sampleMean Q V g - siteMean I K g‖ ≤
      ‖sampleMean Q V (fun x => g x - pairModel X Y x)‖ + exp (-(b^6)) := by
  have hh := hb.trans (le_self_pow₀ (by linarith only [hb] : 1 ≤ b) (by decide : (2:ℕ) ≠ 0))
  have h₁ := hd.transfer hb (complex_mixture X Y hh)
  have h₂ := hk.pair X Y hb
  rw [site_sub,norm_sub_rev] at h₂
  rw [sample_sub]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add_right ?_ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans (sum_errors hb (by decide) (by decide)))

end ScalarWeight
end LiftLaw
end DN
end FourTerm
