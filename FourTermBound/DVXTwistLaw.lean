module

public import FourTermBound.DVXTwistMode
public import FourTermBound.DVDNWeightedProbability

@[expose] public section

/-!
# The tilt of the sampling law is not seen by a spatial linear character

Written by Claude (step C4 for `SampleContacts`; the replacement for DH (5)
in section 2 of the DS note). Astra's `LiftLaw.spatial_event` compares the
actual sampling law of a chart with its unweighted spatial law (the prior)
on events that depend on the seeds modulo an integer. Here the same
comparison is made for the real part of a weight on the seeds that is
multiplied by a factor of modulus at most one under every shift of the first
seed (`DM.TwistedPanel`), for instance a linear character with real
frequencies: its mean under the actual law and its mean under the prior
differ by at most `exp (-(P p^7))`.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid
variable {κ : Type} {d : ℕ} {I : Box} {U : Fiber I d}

variable [Fintype κ] {D : ℕ} {b k : ℝ} {S : Fin I.n → κ → Finset ℤ}
  {f : Space U.W κ → ℝ}
variable [DecidableEq κ] {F : Panel I.n κ → ℂ}

omit [Fintype κ] [DecidableEq κ] in
/-- The mean of the real part of a complex weight against a real function. -/
lemma avg_re_mul {α : Type} (s : Finset α) (F : α → ℂ) (g : α → ℝ) :
    avg s (fun X => (F X).re * g X) = (cavg s (fun X => F X * (g X : ℂ))).re := by
  rw [cavg.re]
  exact congrArg (avg s) (funext fun X => (Complex.re_mul_ofReal _ _).symm)

namespace Range
variable (h : Range U S b k)

/-- `Range.periodic_real` for the real part of a twisted weight. -/
theorem twisted_re (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hh : Profile f D b)
    (hf : ∀ X, ‖F X‖ ≤ 1) (hp : TwistedPanel F)
    (Z : Space U.W κ) (o : κ) (Y : Panel I.n κ) :
    |avg (avg.rectangle S) (fun X => (F X).re * f (h.sample o Y X+Z)) -
      avg (avg.rectangle S) (fun X => (F X).re * f (h.sample o Y X))| ≤ exp (-(b^2)) := by
  have ht := h.twisted hD hd hh hf hp Z o Y
  have e1 : avg (avg.rectangle S) (fun X => (F X).re * f (h.sample o Y X+Z)) =
      (cavg (avg.rectangle S) (fun X => F X * f (h.sample o Y X+Z))).re :=
    avg_re_mul _ F (fun X => f (h.sample o Y X+Z))
  have e2 : avg (avg.rectangle S) (fun X => (F X).re * f (h.sample o Y X)) =
      (cavg (avg.rectangle S) (fun X => F X * f (h.sample o Y X))).re :=
    avg_re_mul _ F (fun X => f (h.sample o Y X))
  rw [e1,e2,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans ht

end Range
end DM

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

namespace Chart
variable (A : Chart p w U)
variable {D : ℕ} {Ψ : A.Coeff → ℝ} {v : ℝ}

/-- `residue_shift` for the real part of a weight that is twisted in the
first seed. -/
theorem twisted_shift (call : Call p C δ w t I f U) (hD : 0 < D)
    (hd : (D:ℝ) ≤ exp (P p^6)) (hΨ : DM.Profile Ψ D (P p^6)) (Z : A.Coeff)
    (G : Inputs A → ℂ) (hg : ∀ u, ‖G u‖ ≤ 1)
    (htw : ∀ Y : Seed A, DM.TwistedPanel (n := I.n) (κ := Option (Fin A.total))
      (fun X => G (X,Y))) :
    |(A.prior call).apply (fun u => (G u).re*Ψ (A.coefficients call u + Z)) -
      (A.prior call).apply (fun u => (G u).re*Ψ (A.coefficients call u))| ≤
        exp (-(P p^12)) := by
  rw [A.prior_apply,A.prior_apply,avg.commute,avg.commute (A.seeds true) (A.seeds false),
    ← avg.sub]
  apply avg.abs_le (A.seeds_pos call false)
  intro Y _
  have h := (A.mixed_range call).twisted_re hD hd hΨ (F := fun X => G (X,Y))
    (fun _ => hg _) (htw Y) Z none Y
  rw [← pow_mul] at h
  exact h

/-- `prior_residue` for the real part of a weight that is twisted in the
first seed. -/
theorem prior_twisted (call : Call p C δ w t I f U) (hD : 0 < D)
    (hd : (D:ℝ) ≤ exp (P p^6)) (hΨ : DM.Profile Ψ D (P p^6)) (hm : DM.ShiftMean Ψ v)
    (G : Inputs A → ℂ) (hg : ∀ u, ‖G u‖ ≤ 1)
    (htw : ∀ Y : Seed A, DM.TwistedPanel (n := I.n) (κ := Option (Fin A.total))
      (fun X => G (X,Y))) :
    |(A.prior call).apply (fun u => (G u).re*Ψ (A.coefficients call u)) -
      v * (A.prior call).apply (fun u => (G u).re)| ≤ exp (-(P p^12)) :=
  hm.transfer (A.prior call) (A.coefficients call) (fun u => (G u).re)
    (fun Y => A.twisted_shift call hD hd hΨ Y G hg htw)

end Chart

namespace LiftLaw
variable {A : Chart p w U} (H : LiftLaw A) (call : Call p C δ w t I f U)

/-- The mean of the real part of a twisted weight under the actual law and
under the prior differ by at most `exp (-(P p^7))`. -/
theorem twisted_mean (G : Inputs A → ℂ) (hg : ∀ u, ‖G u‖ ≤ 1)
    (htw : ∀ Y : Seed A, DM.TwistedPanel (n := I.n) (κ := Option (Fin A.total))
      (fun X => G (X,Y))) :
    |(H.law call).apply (fun L => (G L.R.inputs).re) -
      (A.prior call).apply (fun u => (G u).re)| ≤ exp (-(P p^7)) := by
  have hgr (u : Inputs A) : |(G u).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hg u)
  have he := A.prior_twisted call (by decide) (free_cover call) H.regular H.total G hg htw
  rw [one_mul] at he
  have h1 : (A.prior call).apply (fun u => (G u).re) ≤ 1 :=
    (A.prior call).cap zero_le_one (fun u _ => (le_abs_self _).trans (hgr u))
  have h2 : (A.prior call).apply (fun u => (-1:ℝ) * (G u).re) ≤ 1 :=
    (A.prior call).cap zero_le_one (fun u _ => by
      have h3 := neg_abs_le (G u).re
      linarith only [h3,hgr u])
  rw [(A.prior call).mul] at h2
  have hu : |(A.prior call).apply (fun u => (G u).re)| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [h2],h1⟩
  have hx := tilt_error call (H.normalization call) he hu
  rw [← H.spatial call (fun u => (G u).re)] at hx
  exact hx

end LiftLaw
end DN
end FourTerm
