module

public import FourTermBound.DVXMatchedSample

@[expose] public section

/-!
# The partner models of all keys of the menu, with one error function

Written by Claude (step C7 for `SampleContacts`, towards the probability
bound). `affine_partner_model` gives, for one bounded site function, a
counted list of partner frequencies and an error function on the samples
whose mean is at most `exp(-b^2)`. `keys_partner_model` applies it to the
site function of every key of Astra's menu (`keyFun`) and adds up the error
functions over the keys: the lists do not depend on the sample, the sum of
the errors is one function with mean at most (number of keys) times
`exp(-b^2)`, and at every sample the partner model of every key holds with
that sum as its error.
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

/-- The site function of a key is bounded by one where the function is. -/
theorem keyFun_norm {n d' k' : ℕ} (F : Test d' k') (Hh : ℝ) (gs : Orbit n d' k')
    {a₁ : Pt n → ℝ} (j : DN.Menu.Key d' k') {x : Pt n} (ha : |a₁ x| ≤ 1) :
    ‖keyFun F Hh gs a₁ j x‖ ≤ 1 := by
  show ‖((a₁ x * (DH.placed F Hh j gs).test F x : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
  have hc := F.cap ((DH.placed F Hh j gs).X x) ((DH.placed F Hh j gs).Z x)
  have ht : |(DH.placed F Hh j gs).test F x| ≤ 1 := by
    unfold Orbit.test
    rw [abs_of_nonneg hc.1]
    exact hc.2
  calc |a₁ x| * |(DH.placed F Hh j gs).test F x| ≤ 1 * 1 :=
        mul_le_mul ha ht (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

variable {p d C : ℕ} {w t δ b : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- The partner models of all keys of the menu at every sample, with fixed
lists and one error function. -/
theorem keys_partner_model (hb : budget p w ≤ b) (hE : b^10000 ≤ E p)
    {d' k' : ℕ} (F : Test d' k') (Hh : ℝ) (gs : Orbit I.n d' k') (a₁ : Pt I.n → ℝ)
    (ha : ∀ x ∈ I.sites, |a₁ x| ≤ 1) :
    ∃ (NN : DN.Menu.Key d' k' → ℕ) (ξ : ∀ j, Fin (NN j) → Fin I.n → ℝ)
      (qq : ∀ j, Fin (NN j) → ℕ) (u : Drawn ((S.actualDensities call).atlas y) → ℝ),
      (∀ j, (NN j:ℝ) ≤ exp (b^10000)) ∧
      (∀ j i, 0 < qq j i ∧ (qq j i:ℝ) ≤ exp (b^10000)) ∧
      (∀ R ∈ (S.draw call y).nodes, 0 ≤ u R) ∧
      (S.draw call y).apply u ≤ ((DN.Menu.keys d' k' Hh).card:ℝ) * exp (-(b^2)) ∧
      ∀ R ∈ (S.draw call y).nodes, ∀ j ∈ DN.Menu.keys d' k' Hh,
        PieceModel ((S.actualDensities call).atlas y).box R.R.site (keyFun F Hh gs a₁ j) b
          (exp (b^10000)) (u R) (ξ j) (qq j) := by
  have h := fun j : DN.Menu.Key d' k' =>
    affine_partner_model S call y hb hE (keyFun F Hh gs a₁ j)
      (fun x hx => keyFun_norm F Hh gs j (ha x hx))
  choose NN ξ qq u hN hq hu0 hu hmod using h
  refine ⟨NN,ξ,qq,fun R => ∑ j ∈ DN.Menu.keys d' k' Hh, u j R,hN,hq,?_,?_,?_⟩
  · intro R hR
    exact Finset.sum_nonneg fun j _ => hu0 j R hR
  · refine (Rule.apply_sum (S.draw call y) (DN.Menu.keys d' k' Hh) u).trans_le ?_
    calc ∑ j ∈ DN.Menu.keys d' k' Hh, (S.draw call y).apply (u j)
        ≤ ∑ j ∈ DN.Menu.keys d' k' Hh, exp (-(b^2)) := Finset.sum_le_sum fun j _ => hu j
      _ = ((DN.Menu.keys d' k' Hh).card:ℝ) * exp (-(b^2)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
  · intro R hR j hj
    exact PieceModel.mono (exp_pos _)
      (Finset.single_le_sum (f := fun i => u i R) (fun i _ => hu0 i R hR) hj) (hmod j R hR)

end atlas

end DX
end FourTerm
