module

public import FourTermBound.DVXAffineModels
public import FourTermBound.DVXPartner

@[expose] public section

/-!
# A partner frequency on a frozen piece

Written by Claude (step C6 for `SampleContacts`; DS section 4, from "Apply DP
with j = 2" to formula (7)). The statement of `DVXPartner` at order two: if
a bounded function along a sample path has a noticeable mean against an
exponential phase on a slice, then one atom of its affine model (a site
twist times an exponential phase in the site variables) has a noticeable
mean against the same phase, and after freezing the twist the exponential
phase in the site variables alone keeps a noticeable mean on one piece of a
plan.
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
variable {A : Chart p w U}

/-- From the models at order two: a fixed counted list of atoms and one
function with small mean such that, for every sample, slice and exponential
phase whose mean against the given function exceeds the value of that
function at the sample, one atom of the list has a mean of at least the
excess divided by the weight bound. -/
theorem affine_partner_atom {Q : Rule (Drawn A)} (hQ : AffineModels Q b) (hb : 100 ≤ b)
    (g : Pt I.n → ℂ) (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1) :
    ∃ (n : ℕ) (v : Fin n → Pt I.n → ℂ) (u : Drawn A → ℝ),
      (n:ℝ) ≤ exp (b^10000) ∧
      (∀ i, TwistPhase A (b^10000) (v i)) ∧
      (∀ R ∈ Q.nodes, 0 ≤ u R) ∧ Q.apply u ≤ exp (-(b^2)) ∧
      ∀ R ∈ Q.nodes, ∀ V, DI.Slice b A.box V → ∀ χ, Phase A.total χ →
        u R < ‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ →
        ∃ i, ‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R ≤
          exp (b^10000) * ‖cavg V.support (fun z => v i (R.R.site z) * χ z)‖ := by
  obtain ⟨m,u,⟨n,c,v,hc,hv,hm⟩,-,hu,hs⟩ := hQ g hg
  refine ⟨n,v,u,?_,hv,?_,hu,?_⟩
  · have h0 : 0 ≤ ∑ i, ‖c i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith only [hc,h0]
  · intro R hR
    have h := hs R hR (DH.whole A.box) (DH.whole_slice hb A.box)
      (fun x => wave (∑ i, (0:ℝ) * (x i : ℝ))) ⟨fun _ => 0,fun _ => rfl⟩
    exact (norm_nonneg _).trans h
  · intro R hR V hV χ hχ hpos
    have h1 := hs R hR V hV χ hχ
    have e : ∀ z, g (R.R.site z) * χ z =
        (g (R.R.site z) - m (R.R.site z)) * χ z +
          ∑ i, c i * (v i (R.R.site z) * χ z) := by
      intro z
      have e2 : ∑ i, c i * (v i (R.R.site z) * χ z) = m (R.R.site z) * χ z := by
        rw [hm (R.R.site z),Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      rw [e2]
      ring
    have e3 : cavg V.support (fun z => g (R.R.site z) * χ z) =
        cavg V.support (fun z => (g (R.R.site z) - m (R.R.site z)) * χ z) +
          ∑ i, c i * cavg V.support (fun z => v i (R.R.site z) * χ z) := by
      rw [cavg.congr (fun z _ => e z),cavg.add,cavg_lin]
    have h2 : ‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ ≤
        u R + ∑ i, ‖c i‖ * ‖cavg V.support (fun z => v i (R.R.site z) * χ z)‖ := by
      rw [e3]
      refine (norm_add_le _ _).trans (add_le_add h1 ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
    exact mixture_pick c _ (exp_pos _) (sub_pos.mpr hpos) hc (by linarith only [h2])

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- DS section 4 up to formula (7), for the actual sampling rule. There are
a counted list of frequencies in the site variables, each with a modulus,
and one nonnegative function `u` with small mean, such that: whenever the
mean of the given function along a sample path against an exponential phase
`χ` on a slice exceeds `u` at the sample, one frequency `ξ` of the list has,
on one piece of any plan with its modulus whose mesh is fine enough, a mean
of `wave (ξ . site) * χ` of at least the excess divided by the weight bound,
less the two losses of the freezing. -/
theorem affine_partner_piece (hb : budget p w ≤ b) (hE : b^10000 ≤ E p)
    (g : Pt I.n → ℂ) (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1) :
    ∃ (n : ℕ) (ξ : Fin n → Fin I.n → ℝ) (q : Fin n → ℕ)
      (u : Drawn ((S.actualDensities call).atlas y) → ℝ),
      (n:ℝ) ≤ exp (b^10000) ∧
      (∀ i, 0 < q i ∧ (q i:ℝ) ≤ exp (b^10000)) ∧
      (∀ R ∈ (S.draw call y).nodes, 0 ≤ u R) ∧
      (S.draw call y).apply u ≤ exp (-(b^2)) ∧
      ∀ R ∈ (S.draw call y).nodes,
      ∀ V, DI.Slice b ((S.actualDensities call).atlas y).box V →
      ∀ χ, Phase ((S.actualDensities call).atlas y).total χ →
        u R < ‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ →
        ∃ i, ∀ (M : ℕ) (Q : Parts.Plan V (q i) M),
          (((S.actualDensities call).atlas y).total:ℝ)/M +
              exp (b^10000) * (16 * ((S.actualDensities call).atlas y).total / M) <
            (‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R) / exp (b^10000) →
          ∃ x ∈ Q.starts,
            (‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R) / exp (b^10000) -
                (((S.actualDensities call).atlas y).total:ℝ)/M -
                exp (b^10000) * (16 * ((S.actualDensities call).atlas y).total / M) ≤
              ‖cavg (Q.piece x).support
                (fun z => wave (∑ j, ξ i j * (R.R.site z j : ℝ)) * χ z)‖ := by
  have hl : 100 ≤ b := S.reference.big.trans ((budget_ge p w).trans hb)
  obtain ⟨n,v,u,hn,hv,hu0,hu,hs⟩ := affine_partner_atom (affine_models S call y hb hE) hl g hg
  have hv' : ∀ i, ∃ (τ χ' : Pt I.n → ℂ),
      Twist ((S.actualDensities call).atlas y) (b^10000) τ ∧ Phase I.n χ' ∧
        ∀ x, v i x = τ x * χ' x := hv
  choose τ χ' hτ hχ' he using hv'
  have hθ : ∀ i, ∃ θ : Fin I.n → ℝ, ∀ x, χ' i x = wave (∑ j, θ j * (x j : ℝ)) := hχ'
  choose ξ hξ using hθ
  have hr : (0:ℝ) ≤ b^10000 := pow_nonneg (le_trans (by norm_num) hl) 10000
  have hfreeze := fun i => twist_part_atlas S call y (hτ i) hr
  choose q hq0 hq1 hL using hfreeze
  refine ⟨n,ξ,q,u,hn,fun i => ⟨hq0 i,hq1 i⟩,hu0,hu,?_⟩
  intro R hR V hV χ hχ hpos
  obtain ⟨i,hi⟩ := hs R hR V hV χ hχ hpos
  refine ⟨i,fun M Q hloss => ?_⟩
  have hW : (0:ℝ) < exp (b^10000) := exp_pos _
  have hcav : cavg V.support (fun z => v i (R.R.site z) * χ z) =
      cavg V.support (fun z => τ i (R.R.site z) * (χ' i (R.R.site z) * χ z)) :=
    cavg.congr (fun z _ => by rw [he i (R.R.site z),mul_assoc])
  have ha : (‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R) / exp (b^10000) ≤
      ‖cavg V.support (fun z => τ i (R.R.site z) * (χ' i (R.R.site z) * χ z))‖ := by
    rw [← hcav,div_le_iff₀' hW]
    exact hi
  have hg' : ∀ z ∈ V.support, ‖χ' i (R.R.site z) * χ z‖ ≤ 1 := by
    intro z _
    rw [norm_mul,(hχ' i).unit,hχ.unit,mul_one]
  obtain ⟨x,hx,hfin⟩ := hL i M V Q b hV R hR
    (fun z => χ' i (R.R.site z) * χ z) hg' (lt_of_lt_of_le hloss ha)
  refine ⟨x,hx,?_⟩
  have e : cavg (Q.piece x).support (fun z => χ' i (R.R.site z) * χ z) =
      cavg (Q.piece x).support
        (fun z => wave (∑ j, ξ i j * (R.R.site z j : ℝ)) * χ z) :=
    cavg.congr (fun z _ => by rw [hξ i (R.R.site z)])
  rw [← e]
  linarith only [hfin,ha]

end atlas

end DX

end FourTerm
