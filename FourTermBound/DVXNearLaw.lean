module

public import FourTermBound.DVXNearCut
public import FourTermBound.DVXTwistLaw

@[expose] public section

/-!
# The sampling law and the prior give "close to an integer" nearly the same weight

Written by Claude (step C4 for `SampleContacts`; the replacement for DH (5)
in section 2 of the DS note: "This transfers ... to the unweighted spatial
law at twice the tolerance"). A real quantity of the two seeds that is
additive in the first seed (for instance a real linear combination of
entries of the sum of the two seeds) has waves that are twisted weights, so
`LiftLaw.twisted_mean` compares their means under the actual law of a chart
and under its prior. With `DX.near_transfer` the event that the quantity is
within `tol` of an integer has, under the actual law, at most the weight
that the prior gives to "within `2*tol` of an integer", up to two small
errors.
-/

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

open DT

variable {A : Chart p w U}

/-- A wave of a quantity that is additive in the first seed is a twisted
weight in the first seed. -/
lemma wave_twisted (s : Inputs A → ℝ) (lam : Seed A → ℝ)
    (hs : ∀ (X V Y : Seed A), s (X + V,Y) = s (X,Y) + lam V) (m : ℤ) (c₀ : ℂ)
    (Y : Seed A) :
    DM.TwistedPanel (n := I.n) (κ := Option (Fin A.total))
      (fun X => c₀ * wave ((m:ℝ) * s (X,Y))) := by
  refine ⟨fun V => wave ((m:ℝ) * lam V),fun V => (wave.norm _).le,fun X V => ?_⟩
  show c₀ * wave ((m:ℝ) * s ((X : Seed A) + (V : Seed A),Y)) =
    c₀ * wave ((m:ℝ) * s (X,Y)) * wave ((m:ℝ) * lam V)
  rw [hs X V Y,mul_add,wave.add,mul_assoc]

namespace LiftLaw
variable (H : LiftLaw A) (call : Call p C δ w t I f U)

/-- For a quantity `s` of the two seeds that is additive in the first seed:
the weight of "`s` is within `tol` of an integer" under the actual law is at
most the weight of "`s` is within `2*tol` of an integer" under the prior,
plus `2*exp (-ee)` and `exp (14*bb*ee - P p^7)`, whenever
`exp (-bb) ≤ tol`, `100 ≤ bb ≤ ee`. -/
theorem near_event (s : Inputs A → ℝ) (lam : Seed A → ℝ)
    (hs : ∀ (X V Y : Seed A), s (X + V,Y) = s (X,Y) + lam V)
    {tol bb ee : ℝ} (ht : 0 < tol) (hB : 100 ≤ bb) (hbt : exp (-bb) ≤ tol)
    (hE : bb ≤ ee) :
    (H.law call).prob (fun L => |residual (s L.R.inputs)| ≤ tol) ≤
      (A.prior call).prob (fun u => |residual (s u)| ≤ 2*tol) + 2*exp (-ee) +
        exp (14*bb*ee) * exp (-(P p^7)) :=
  DX.near_transfer (H.law call) (A.prior call) (fun L => s L.R.inputs) s ht hB hbt hE
    (fun m c₀ hc => H.twisted_mean call (fun u => c₀ * wave ((m:ℝ) * s u))
      (fun u => by
        rw [norm_mul,wave.norm,mul_one]
        exact hc)
      (fun Y => wave_twisted s lam hs m c₀ Y))

end LiftLaw
end DN
end FourTerm
