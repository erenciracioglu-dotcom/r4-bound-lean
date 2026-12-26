module

public import FourTermBound.DVXWindowContacts

@[expose] public section

/-!
# The two inputs of `window_contacts` for the sampling rule of an atlas

Written by Claude (step C7 for `SampleContacts`, the assembly). For the chart
of an atlas at a centre and its sampling rule `S.draw call y` (which is the
rule of the lift law `S.precise call y`), the two hypotheses of
`window_contacts` that are not numerical conditions are provided, both for
the function cut off at absolute value one:

* `atlas_factors`: the factor property of section 2 (`window_factor`);
* `atlas_partners`: the partner models of all keys of the menu, for every
  fixed orbit, with whole-number bounds for the lengths of the lists and for
  the moduli (`keys_partner_model`).

Their own hypotheses are numerical conditions on the two scales `bm` and `b`
against the budget and the scale `E p` of the chart.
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

variable {p d C : ℕ} {w t δ b : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- The factor property of section 2 for the cut-off function, under the
sampling rule of an atlas. -/
theorem atlas_factors {bm τ L : ℝ}
    {keep : Fin ((S.actualDensities call).atlas y).total → Prop}
    (hb : budget p w ≤ bm) (hE : bm^10000 ≤ E p) (hbm : (10:ℝ)^600 ≤ bm)
    (hτ : 2 * bm^7000000 ≤ τ) (hδ : 2 * exp (-(bm^2/2)) ≤ Signal.cutoff (B p))
    (hL : 2 * bm^52500 ≤ L)
    (hkeep : ∀ j, keep j → exp τ ≤ (((S.actualDensities call).atlas y).sides j : ℝ))
    (a : Pt I.n → ℝ) :
    WindowFactors (A := (S.actualDensities call).atlas y) (S.draw call y) bm
      (Signal.cutoff (B p)) L keep (clampOne a) :=
  window_factor S call y hb hE hbm hτ hδ hL hkeep (clampOne a) (fun x _ => clampOne_abs a x)

/-- The partner models of all keys for the cut-off function and every fixed
orbit, under the sampling rule of an atlas. -/
theorem atlas_partners (hb : budget p w ≤ b) (hE : b^10000 ≤ E p) {Mq : ℕ}
    (hMq : exp (b^10000) ≤ Mq) {d' k' : ℕ} (F : Test d' k') (Hh : ℝ) (a : Pt I.n → ℝ) :
    ∀ gs : Orbit I.n d' k',
      ∃ (NN : DN.Menu.Key d' k' → ℕ) (ξ : ∀ j, Fin (NN j) → Fin I.n → ℝ)
        (qq : ∀ j, Fin (NN j) → ℕ) (u : Drawn ((S.actualDensities call).atlas y) → ℝ),
        (∀ j, NN j ≤ ⌊exp (b^10000)⌋₊) ∧ (∀ j i, 0 < qq j i ∧ qq j i ≤ Mq) ∧
        (∀ R ∈ (S.draw call y).nodes, 0 ≤ u R) ∧
        (S.draw call y).apply u ≤ ((DN.Menu.keys d' k' Hh).card:ℝ) * exp (-(b^2)) ∧
        ∀ R ∈ (S.draw call y).nodes, ∀ j ∈ DN.Menu.keys d' k' Hh,
          PieceModel ((S.actualDensities call).atlas y).box R.R.site
            (keyFun F Hh gs (clampOne a) j) b (exp (b^10000)) (u R) (ξ j) (qq j) := by
  intro gs
  obtain ⟨NN,ξ,qq,u,hN,hq,hu0,hu,hmod⟩ := keys_partner_model S call y hb hE F Hh gs
    (clampOne a) (fun x _ => clampOne_abs a x)
  exact ⟨NN,ξ,qq,u,fun j => Nat.le_floor (hN j),
    fun j i => ⟨(hq j i).1,Nat.cast_le.mp ((hq j i).2.trans hMq)⟩,hu0,hu,hmod⟩

end atlas

end DX
end FourTerm
