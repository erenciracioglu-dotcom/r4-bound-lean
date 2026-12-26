module

public import FourTermBound.DVXAffinePartner

@[expose] public section

/-!
# What the models of DS section 4 give at one sample

Written by Claude (step C6 for `SampleContacts`; DS section 4, formula (7)).
`PieceModel` is the last clause of `affine_partner_piece`, read at one
sample: a counted list of frequencies in the site variables, with moduli,
such that whenever the given site function along the sample path has a mean
above `ε` against an exponential phase on a slice of the box, one frequency
of the list has a large mean against that phase on one piece of any fine
enough plan. The statements on one window take this as a hypothesis, so
that they do not depend on the sampling rule; `affine_partner_model` is
`affine_partner_piece` in this form.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

open DN DN.LiftLaw DP DT Cubes Cubes.Count
open scoped ComplexConjugate

/-- The partner frequencies of a site function at one sample. -/
def PieceModel (J : Box) {nS : ℕ} (site : Pt J.n → Pt nS) (g : Pt nS → ℂ) (bs Cw ε : ℝ)
    {N : ℕ} (ξ : Fin N → Fin nS → ℝ) (q : Fin N → ℕ) : Prop :=
  ∀ V : Progressions J.n, DI.Slice bs J V → ∀ χ : Pt J.n → ℂ, Phase J.n χ →
    ε < ‖cavg V.support (fun z => g (site z) * χ z)‖ →
    ∃ i, ∀ (M : ℕ) (Q : Parts.Plan V (q i) M),
      (J.n:ℝ)/M + Cw * (16 * J.n / M) <
        (‖cavg V.support (fun z => g (site z) * χ z)‖ - ε) / Cw →
      ∃ x ∈ Q.starts,
        (‖cavg V.support (fun z => g (site z) * χ z)‖ - ε) / Cw - (J.n:ℝ)/M -
            Cw * (16 * J.n / M) ≤
          ‖cavg (Q.piece x).support
            (fun z => wave (∑ j, ξ i j * (site z j : ℝ)) * χ z)‖

variable {p d C : ℕ} {w t δ b : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- `affine_partner_piece` with its last clause written as `PieceModel`. -/
theorem affine_partner_model (hb : budget p w ≤ b) (hE : b^10000 ≤ E p)
    (g : Pt I.n → ℂ) (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1) :
    ∃ (n : ℕ) (ξ : Fin n → Fin I.n → ℝ) (q : Fin n → ℕ)
      (u : Drawn ((S.actualDensities call).atlas y) → ℝ),
      (n:ℝ) ≤ exp (b^10000) ∧
      (∀ i, 0 < q i ∧ (q i:ℝ) ≤ exp (b^10000)) ∧
      (∀ R ∈ (S.draw call y).nodes, 0 ≤ u R) ∧
      (S.draw call y).apply u ≤ exp (-(b^2)) ∧
      ∀ R ∈ (S.draw call y).nodes,
        PieceModel ((S.actualDensities call).atlas y).box R.R.site g b (exp (b^10000))
          (u R) ξ q :=
  affine_partner_piece S call y hb hE g hg

end atlas

end DX
end FourTerm
