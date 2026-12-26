module

public import FourTermBound.DVXRightTerms

@[expose] public section

/-!
# The right factor in the coordinates of the point

Written by Claude (step C7 for `SampleContacts`, part a3 of the plan in the
work log). The right-hand end of the reassembled product of a window is the
stacked inserted map at the pivot inverse of the rational parts of the
agreement, times Astra's rational part of the top orbit. `stack_right_actual`
writes it, at every point `y` of the support of the progression, as one
rational point: the denominator is

  step ^ 2 * (2 * (denominator of the pivots * common denominator * q)),

and the numerators are Astra's lines (horizontal part) and quadrics
(central part) with integer coefficients, evaluated at the coordinates of
`y`. This is the form of the right factor in the raw form of statement 4;
the statement is given for any numbering `τ` of the coordinates by an index
type, so that it can be used with Astra's `Labels`.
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

variable {m' d k N : ℕ} {H₀ : AddSubgroup (Vec k)}
  {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ}

theorem stack_right_actual {ι : Type} [Fintype ι] (τ : ι ≃ Fin N) (V : Progressions N)
    {J : Box} (σ : Fin (J.n + m') ≃ Fin N) {L : ℝ} (hk : DH.Param K₀ L)
    (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀)
    (C₀ : Phase.IntegralAction (stackInsertion (0 : Pt m') q hi)) (hq : 0 < q)
    {r₀ : Orbit J.n d k} (Rt : DH.RationalPart q r₀) (S : DK.Frame (d + k * (m' + 1)))
    {Ls : ℝ} {g : Fin (d + k * (m' + 1)) → Pt J.n → ℝ}
    (R : ∀ j, Phase.Parts J Ls (g j)) (α : Fin (d + k * (m' + 1)) → ℝ)
    (β : Fin (d + k * (m' + 1)) → Fin m' → ℝ) :
    ∃ (X : Fin d → DQ.Line ι) (Y : Fin k → DQ.Quadric ι), ∀ y ∈ V.support,
      F.G.prod
          ((stackInsertion (frozenOffset V σ y) q hi).J
            (Signal.Selection.inverse S (fun j => Phase.rational R (keptIndex V σ y) j +
              intPart (α j) (β j) (frozenOffset V σ y))))
          (DQ.pair q (Rt.U (keptIndex V σ y)) (Rt.V (keptIndex V σ y))) =
        DQ.pair (V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)))
          (fun i => (X i).eval (fun r => y (τ r)))
          (fun j => (Y j).eval (fun r => y (τ r))) := by
  have hQ : 0 < Signal.Selection.denominator S * Phase.commonQ R :=
    Nat.mul_pos (Signal.Selection.denominator_pos S) (Phase.common_pos R)
  have hn : ∀ i, IntAff (fun x : Pt (J.n + m') =>
      Signal.Selection.numerator S (agreeNum R α β x) i) :=
    numerator_intAff S (agreeNum_intAff R α β)
  have hz : ∀ t, IntAff (fun x : Pt (J.n + m') => frozenPart x t) :=
    fun t => frozenPart_intAff t
  have hU : ∀ i, IntAff (fun x : Pt (J.n + m') => Rt.U (keptPart x) i) :=
    fun i => IntAff.comp (rational_U_intAff hq Rt i) (fun l => keptPart_intAff l)
  have hV : ∀ j, IntQuad (fun x : Pt (J.n + m') => 2 * Rt.V (keptPart x) j) :=
    fun j => IntQuad.comp (rational_V_intQuad hq Rt j) (fun l => keptPart_intAff l)
  obtain ⟨h1,h2⟩ := right_numerators F.G C₀.X
    (Signal.Selection.denominator S * Phase.commonQ R) q
    (z := fun x : Pt (J.n + m') => frozenPart x)
    (nn := fun x => Signal.Selection.numerator S (agreeNum R α β x))
    (U := fun x => Rt.U (keptPart x)) (Vv := fun x => Rt.V (keptPart x)) hz hn hU hV
  obtain ⟨X,Y,hXY⟩ := actual_pair τ V σ h1 h2
    (2 * (Signal.Selection.denominator S * Phase.commonQ R * q))
  refine ⟨X,Y,fun y hy => ?_⟩
  refine Eq.trans ?_ (hXY y hy)
  rw [← keptPart_index V σ y,← frozenPart_index V σ y,
    inverse_agree S R α β (indexVar V σ y)]
  exact stack_right_doubled hk (frozenPart (indexVar V σ y)) hi C₀ hQ hq
    (Signal.Selection.numerator S (agreeNum R α β (indexVar V σ y)))
    (Rt.U (keptPart (indexVar V σ y))) (Rt.V (keptPart (indexVar V σ y)))

end DX
end FourTerm
