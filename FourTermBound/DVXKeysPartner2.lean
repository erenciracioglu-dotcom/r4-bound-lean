module

public import FourTermBound.DVXAffine2Models
public import FourTermBound.DVXAtlasInputs

@[expose] public section

/-!
# The partner models of all keys of the menu, with free sizes

Written by Claude (step C7 for `SampleContacts`, the assembly, second form).
`keys_partner_model2` and `atlas_partners2` are `keys_partner_model` and
`atlas_partners` with `affine_partner_model2` in the place of
`affine_partner_model`: the slice scale `s`, the scale `s₁` of the net of
slices (with `s ≤ s₁ / 100`), the comparison scale
`κ`, the level `L`, the rate `ρ`, the bound `l` for the lists, the constant
`Cw` and the two bills `e₁`, `e₂` are free, with their conditions as
hypotheses. `atlas_partners2` has the form of the hypothesis `hpart` of
`window_contacts`, with `bs := s` and
`e := (number of keys) * (2 * (e₁ + e₂))`.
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

variable {p d C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)
variable {L ρ κ ε s s₁ b₀ e₁ e₂ l Cw : ℝ}

/-- The partner models of all keys of the menu at every sample, with fixed
lists and one error function, with free sizes. -/
theorem keys_partner_model2 (hb₀ : budget p w ≤ b₀) (hE₀ : b₀^100 ≤ E p)
    (hκ : budget p w ≤ κ) (hEκ : κ^100 ≤ E p) (hs₁ : 100 ≤ s₁)
    (hss : s ≤ s₁/100)
    (hn : (((S.actualDensities call).atlas y).total:ℝ) ≤ s₁) (hsκ : s₁ ≤ κ)
    (hL : 1 ≤ L) (hρ : 0 < ρ) (hε : 0 < ε)
    (hbill : (4:ℝ)^((S.actualDensities call).atlas y).total *
      (exp (-κ) + exp (κ^60) * (2^I.n * (ρ * ρ))) ≤ (ε^2)^2)
    (he₁ : exp ((6+18*((S.actualDensities call).atlas y).total)*s₁) * (L * ε) +
      exp (-(s₁/100)) * L ≤ e₁)
    (he₂ : exp (((S.actualDensities call).atlas y).total*s) *
      (exp (b₀^23) * (1/(2*L)) + (1 + 1/ρ + L) * (2*tol p)) ≤ e₂)
    (hl : 2*(2*(1/ρ^2) + 1/ρ) ≤ l) (hs100 : 100 ≤ s)
    (hlC : l ≤ Cw) (hrC : exp (κ^60) ≤ Cw)
    {d' k' : ℕ} (F : Test d' k') (Hh : ℝ) (gs : Orbit I.n d' k') (a₁ : Pt I.n → ℝ)
    (ha : ∀ x ∈ I.sites, |a₁ x| ≤ 1) :
    ∃ (NN : DN.Menu.Key d' k' → ℕ) (ξ : ∀ j, Fin (NN j) → Fin I.n → ℝ)
      (qq : ∀ j, Fin (NN j) → ℕ) (u : Drawn ((S.actualDensities call).atlas y) → ℝ),
      (∀ j, (NN j:ℝ) ≤ l) ∧
      (∀ j i, 0 < qq j i ∧ (qq j i:ℝ) ≤ exp (κ^60)) ∧
      (∀ R ∈ (S.draw call y).nodes, 0 ≤ u R) ∧
      (S.draw call y).apply u ≤ ((DN.Menu.keys d' k' Hh).card:ℝ) * (2*(e₁+e₂)) ∧
      ∀ R ∈ (S.draw call y).nodes, ∀ j ∈ DN.Menu.keys d' k' Hh,
        PieceModel ((S.actualDensities call).atlas y).box R.R.site (keyFun F Hh gs a₁ j)
          s Cw (u R) (ξ j) (qq j) := by
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hCw : 0 < Cw := lt_of_lt_of_le hl0 hlC
  have h := fun j : DN.Menu.Key d' k' =>
    affine_partner_model2 S call y hb₀ hE₀ hκ hEκ hs₁ hss hn hsκ hL hρ hε hbill he₁ he₂ hl hs100
      hlC hrC (keyFun F Hh gs a₁ j) (fun x hx => keyFun_norm F Hh gs j (ha x hx))
  choose NN ξ qq u hN hq hu0 hu hmod using h
  refine ⟨NN,ξ,qq,fun R => ∑ j ∈ DN.Menu.keys d' k' Hh, u j R,hN,hq,?_,?_,?_⟩
  · intro R hR
    exact Finset.sum_nonneg fun j _ => hu0 j R hR
  · refine (Rule.apply_sum (S.draw call y) (DN.Menu.keys d' k' Hh) u).trans_le ?_
    calc ∑ j ∈ DN.Menu.keys d' k' Hh, (S.draw call y).apply (u j)
        ≤ ∑ j ∈ DN.Menu.keys d' k' Hh, 2*(e₁+e₂) := Finset.sum_le_sum fun j _ => hu j
      _ = ((DN.Menu.keys d' k' Hh).card:ℝ) * (2*(e₁+e₂)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
  · intro R hR j hj
    exact PieceModel.mono hCw
      (Finset.single_le_sum (f := fun i => u i R) (fun i _ => hu0 i R hR) hj) (hmod j R hR)

/-- The partner models of all keys for the cut-off function and every fixed
orbit, under the sampling rule of an atlas, with free sizes and with
whole-number bounds for the lengths of the lists and for the moduli. -/
theorem atlas_partners2 (hb₀ : budget p w ≤ b₀) (hE₀ : b₀^100 ≤ E p)
    (hκ : budget p w ≤ κ) (hEκ : κ^100 ≤ E p) (hs₁ : 100 ≤ s₁)
    (hss : s ≤ s₁/100)
    (hn : (((S.actualDensities call).atlas y).total:ℝ) ≤ s₁) (hsκ : s₁ ≤ κ)
    (hL : 1 ≤ L) (hρ : 0 < ρ) (hε : 0 < ε)
    (hbill : (4:ℝ)^((S.actualDensities call).atlas y).total *
      (exp (-κ) + exp (κ^60) * (2^I.n * (ρ * ρ))) ≤ (ε^2)^2)
    (he₁ : exp ((6+18*((S.actualDensities call).atlas y).total)*s₁) * (L * ε) +
      exp (-(s₁/100)) * L ≤ e₁)
    (he₂ : exp (((S.actualDensities call).atlas y).total*s) *
      (exp (b₀^23) * (1/(2*L)) + (1 + 1/ρ + L) * (2*tol p)) ≤ e₂)
    (hl : 2*(2*(1/ρ^2) + 1/ρ) ≤ l) (hs100 : 100 ≤ s)
    (hlC : l ≤ Cw) (hrC : exp (κ^60) ≤ Cw)
    {Nm Mq : ℕ} (hNm : l ≤ Nm) (hMq : exp (κ^60) ≤ Mq)
    {d' k' : ℕ} (F : Test d' k') (Hh : ℝ) (a : Pt I.n → ℝ) :
    ∀ gs : Orbit I.n d' k',
      ∃ (NN : DN.Menu.Key d' k' → ℕ) (ξ : ∀ j, Fin (NN j) → Fin I.n → ℝ)
        (qq : ∀ j, Fin (NN j) → ℕ) (u : Drawn ((S.actualDensities call).atlas y) → ℝ),
        (∀ j, NN j ≤ Nm) ∧ (∀ j i, 0 < qq j i ∧ qq j i ≤ Mq) ∧
        (∀ R ∈ (S.draw call y).nodes, 0 ≤ u R) ∧
        (S.draw call y).apply u ≤ ((DN.Menu.keys d' k' Hh).card:ℝ) * (2*(e₁+e₂)) ∧
        ∀ R ∈ (S.draw call y).nodes, ∀ j ∈ DN.Menu.keys d' k' Hh,
          PieceModel ((S.actualDensities call).atlas y).box R.R.site
            (keyFun F Hh gs (clampOne a) j) s Cw (u R) (ξ j) (qq j) := by
  intro gs
  obtain ⟨NN,ξ,qq,u,hN,hq,hu0,hu,hmod⟩ := keys_partner_model2 S call y hb₀ hE₀ hκ hEκ hs₁ hss hn
    hsκ hL hρ hε hbill he₁ he₂ hl hs100 hlC hrC F Hh gs (clampOne a)
    (fun x _ => clampOne_abs a x)
  exact ⟨NN,ξ,qq,u,fun j => Nat.cast_le.mp ((hN j).trans hNm),
    fun j i => ⟨(hq j i).1,Nat.cast_le.mp ((hq j i).2.trans hMq)⟩,hu0,hu,hmod⟩

end atlas

end DX
end FourTerm
