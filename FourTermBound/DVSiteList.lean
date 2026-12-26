module

public import FourTermBound.DVSameBand
public import FourTermBound.DVFactorPanel
public import FourTermBound.DVForecastTests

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
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)


open LiftLaw.ScalarWeight
variable (Z : Window A)

def raiseTo (hb : B p ≤ b) : Segment A b where
  V := Z.V
  fits := DP.enlarge Z.fits hb
  room := hb
  small := (source Z).small
  divides := (source Z).divides


lemma volume_independent {b' : ℝ} (K : Segment A b')
    (he : ∀ x : Pt I.n, J.realMass R h x = K.realMass R h x)
    (h₁ : J.plane R = K.plane R) (h₂ : ∀ x, J.labelsAt R x = K.labelsAt R x)
    (g : Pt I.n → ℝ) : J.scalarMean R h g = K.scalarMean R h g := by
  unfold scalarMean
  apply avg.congr
  intro i _
  rw [weight,weight,volumeAt,volumeAt,he,h₁,h₂]

lemma same_segment {b' : ℝ} (K : Segment A b') (hs : J.V = K.V)
    (g : Pt I.n → ℝ) : J.scalarMean R h g = K.scalarMean R h g := by
  apply J.volume_independent R h K _ _ _ g
  · intro i
    apply R.D.same_domain J.paired h J.room K.paired K.room
    · cases J; cases K; simp only at hs; subst_vars; rfl
    cases J; cases K; simp only at hs; subst_vars; rfl
  · cases J; cases K; simp only at hs; subst_vars; rfl
  intro i
  cases J; cases K; simp only at hs; subst_vars; rfl

lemma raise_same (hb : B p ≤ b) (g : Pt I.n → ℝ) :
    (raiseTo Z hb).scalarMean R h g = (source Z).scalarMean R h g :=
  (raiseTo Z hb).same_segment R h (source Z) rfl g

def fromSite (g : Pt I.n → ℝ) : Pt I.n → ℂ := fun x => ((g x/2:ℝ):ℂ)
def along (g : Pt I.n → ℝ) := avg J.V.support fun z => g (R.R.site z)

def Close (h : RealSize p A.a) (b : ℝ) (R : Drawn A) (g : Pt I.n → ℝ) :=
  ∀ J : Segment A b, |J.along R g - J.scalarMean R h g| ≤ 2*exp (-b)

lemma real_discrepancy (g : Pt I.n → ℝ) :
    (sampleMean R J.V (fromSite g) - siteMean I (J.scalar h R) (fromSite g)).re =
    (J.along R g - J.scalarMean R h g) / 2 := by
  simp only [sampleMean,siteMean,scalar,along,scalarMean,fromSite,Complex.sub_re,cavg.re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [div_eq_mul_inv,← mul_assoc,avg.mul_right,sub_mul]

variable {R} {h} {g : Pt I.n → ℝ}

lemma close_of_good (hg : R.Good) (he : ¬ Off h b (fromSite g) R) : Close h b R g := by
  intro J
  have hu := Complex.abs_re_le_norm (sampleMean R J.V (fromSite g) -
    siteMean I (J.scalar h R) (fromSite g))
  rw [real_discrepancy,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
  have ht := hu.trans (le_of_not_gt (fun hx => he ⟨hg,J,hx⟩))
  linarith only [ht]

end Segment
end DN
end FourTerm
