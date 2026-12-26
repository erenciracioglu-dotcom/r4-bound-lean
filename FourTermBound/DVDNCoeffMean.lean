module

public import FourTermBound.DVDNCoeffShift
public import FourTermBound.DVShiftAverage
public import FourTermBound.DVAnchor
public import FourTermBound.DVDNBaseMean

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

namespace Chart
variable (A : Chart p w U)
variable {q : ℕ}

variable {D : ℕ} {Ψ : A.Coeff → ℝ} {v : ℝ}

theorem prior_residue (call : Call p C δ w t I f U) (hD : 0 < D)
    (hd : (D:ℝ) ≤ exp (P p^6)) (hΨ : DM.Profile Ψ D (P p^6)) (hm : DM.ShiftMean Ψ v)
    (hq : 0 < q) (hq' : q ≤ T p) (G : Inputs A → ℝ) (hg : ∀ u, |G u| ≤ 1)
    (hper : ∀ X Y V : Seed A, G (X + q • V,Y) = G (X,Y)) :
    |(A.prior call).apply (fun u => G u*Ψ (A.coefficients call u)) -
      v * (A.prior call).apply G| ≤ exp (-(P p^12)) :=
  hm.transfer (A.prior call) (A.coefficients call) G
    (fun Y => A.residue_shift call hD hd hΨ hq hq' Y G hg hper)

theorem prior_coefficient (call : Call p C δ w t I f U) (hD : 0 < D)
    (hd : (D:ℝ) ≤ exp (P p^6)) (hΨ : DM.Profile Ψ D (P p^6)) (hm : DM.ShiftMean Ψ v) :
    |(A.prior call).apply (fun u => Ψ (A.coefficients call u)) - v| ≤ exp (-(P p^12)) := by
  have h := hm.transfer (A.prior call) (A.coefficients call) (fun _ => 1)
    (fun Y => by simpa only [one_mul] using A.free_shift call hD hd hΨ Y)
  simpa only [one_mul,A.full call,mul_one] using h

/-- The spatial test may depend on the evaluated site after the center
has been averaged out. A shift in all nonconstant coefficients is
compensated at the root so that the evaluation stays fixed. -/
theorem prior_singleton (call : Call p C δ w t I f U) (hD : 0 < D)
    (hd : (D:ℝ) ≤ exp (P p^6)) (hΨ : DM.Profile Ψ D (P p^6)) (hm : DM.ShiftMean Ψ v)
    (hr : DM.independentOfRoot none Ψ) {z : Pt A.total} (hz : z ∈ A.box.sites)
    (g : Pt I.n → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    |(A.prior call).apply (fun u => g (A.place u z)*Ψ (A.coefficients call u)) -
      v * (A.prior call).apply (fun u => g (A.place u z))| ≤ exp (-(P p^12)) := by
  apply hm.transfer (A.prior call) (A.coefficients call) (fun u => g (A.place u z))
  intro Y
  have he := A.site_shift call hD hd hΨ hz
    (DM.pin_zero Y (show A.homogeneous z none = 1 from rfl)) g hg
  simpa only [DM.pin_same hr] using he

theorem prior_mean (call : Call p C δ w t I f U) (hD : 0 < D)
    (hd : (D:ℝ) ≤ exp (P p^6)) (hΨ : DM.Profile Ψ D (P p^6)) (hm : DM.ShiftMean Ψ v)
    (hr : DM.independentOfRoot none Ψ) (g : Pt I.n → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    |(A.prior call).apply (fun u => avg A.box.sites (g ∘ A.place u)*Ψ (A.coefficients call u)) -
      v * A.baseMean call g| ≤ exp (-(P p^12)) := by
  simp only [baseMean,Function.comp_def,← avg.mul_right]
  rw [Rule.avg_comm _ _ (fun z u => g (A.place u z) * Ψ (A.coefficients call u)),
    Rule.avg_comm _ _ (fun z u => g (A.place u z)),← avg.mul,← avg.sub]
  apply avg.abs_le A.box.present
  exact fun _ hz => A.prior_singleton call hD hd hΨ hm hr hz g hg

end Chart
end DN
end FourTerm
