module

public import FourTermBound.DVXKeepSplit

@[expose] public section

/-!
# The factor of every active row

Written by Claude (step C4 for `SampleContacts`; DS section 2: "select
independent vertical rows spanning all terms with correlation at least
exp(-b^12) in (1)"). `KeptFactors` speaks of a vertical mode whose mean
against the function along a sample exceeds `u₀`. Here it is restated for the
rows of an expansion of a test that are active on a slice in the sense of
`Signal.active`, for a real function on the sites: the amplitude of a row is
the function times the mode, and a mode of an expansion is in the class
`BillTest`. All sizes are still hypotheses.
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
open DN DN.LiftLaw DP DT Cubes Cubes.Count DH

/-- A vertical mode at a budget is a vertical mode at any larger budget. -/
lemma mode_raise {d' k' : ℕ} {F : Test d' k'} {u : Pt k'} {T₁ : Vec d' → ℂ} {β γ : ℝ}
    (h : DJ.Mode F β u T₁) (h0 : 0 ≤ β) (hb : β ≤ γ) : DJ.Mode F γ u T₁ :=
  ⟨fun i => (h.small i).trans (exp_le_exp.mpr (pow_le_pow_left₀ h0 hb 5)),h.cap,h.law,
    fun x y r hr hx hy hxy => (h.lip x y r hr hx hy hxy).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb) hr)⟩

variable {p d C : ℕ} {w t : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

section chart
variable {A : Chart p w U}

/-- DS section 2 for the active rows, on the box of the kept variables. As
`KeptFactors`, for a real function `a` on the sites and for every row `u` of
an expansion `D` of a test that is active at the level `δ` on a slice, on
the samples with `2 * u₀ R < δ`. -/
def ActiveFactors (Q₀ : Rule (Drawn A)) (bm : ℝ) (a : Pt I.n → ℝ) : Prop :=
  ∃ (n : ℕ) (H : Fin n → DG.Term I.n) (q : Fin n → ℕ) (u₀ : Drawn A → ℝ),
    (n:ℝ) ≤ exp (bm^10000) ∧
    (∀ i, Data (H i).F (4*(bm^49)^185) ∧ 0 < q i ∧ (q i:ℝ) ≤ exp (bm^10000)) ∧
    (∀ R ∈ Q₀.nodes, 0 ≤ u₀ R) ∧
    Q₀.apply u₀ ≤ exp (-(bm^2)) ∧
    ∀ R ∈ Q₀.nodes,
    ∀ V : Progressions A.total, DI.Slice bm A.box V →
    ∀ (d' k' : ℕ) (F : Test d' k') (β δ : ℝ) (D : DJ.Expansion F β)
      (g : Orbit A.total d' k') (u : Pt k'),
      Data F bm → 0 ≤ β → β ≤ bm^6 →
      u ∈ Signal.active D V.support (a ∘ R.R.site) g.X g.Z δ → 2 * u₀ R < δ →
      ∃ i, ∀ (M : ℕ) (Q : Parts.Plan V (q i) M) (b₂ L : ℝ) (N m m' : ℕ)
        (σ : Fin (m + m') ≃ Fin A.total),
        (A.total:ℝ)/M + exp (bm^10000) * (16 * A.total / M) <
          δ / 2 / exp (bm^10000) →
        100 ≤ b₂ → (m:ℝ) ≤ b₂^290 →
        (∀ j : Fin m, N ≤ 2 * (Q.group (σ (Fin.castAdd m' j))).len) →
        b₂^200000 ≤ log N →
        Data F b₂ → β ≤ b₂^2 → 4*(bm^49)^185 ≤ b₂^289 →
        exp (-(2*b₂^289)) ≤
          δ / 2 / exp (bm^10000) - (A.total:ℝ)/M -
            exp (bm^10000) * (16 * A.total / M) →
        Pairs.rowLevel b₂ ≤ L →
        exp (Pairs.rowLevel b₂) * (q i:ℝ)^2 ≤ exp L →
        (m:ℝ) * (2 * (M:ℝ)^4) * exp (Pairs.rowLevel b₂) ≤ exp L →
        2 * (m:ℝ)^2 * (2 * (M:ℝ)^4)^2 * exp (Pairs.rowLevel b₂) ≤ exp L →
        ∃ v : Pt 1, smallRow v (exp (10*b₂^290)) ∧ ∀ w₀ : Pt m',
          Nonempty ((ScalarPartner.character (H i).F.G v (H i).g).Factor u F.G
            (Groups.head (restrict V σ)).box L
            (keepPath ((siteOf R.R).perm σ) (Groups.head (restrict V σ)) w₀)
            (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ)) w₀))

theorem active_factor_chart {Q₀ : Rule (Drawn A)} {bm : ℝ} {a : Pt I.n → ℝ}
    (hbm : (10:ℝ)^600 ≤ bm)
    (h : KeptFactors Q₀ bm (fun x => ((a x : ℝ) : ℂ))) : ActiveFactors Q₀ bm a := by
  obtain ⟨n,H,q,u₀,hn,hdat,hu0,hu,hs⟩ := h
  refine ⟨n,H,q,u₀,hn,hdat,hu0,hu,?_⟩
  intro R hR V hV d' k' F β δ D g u hF hβ0 hβ hact hsmall
  have hact' : u ∈ D.rows.filter (fun j =>
      δ ≤ ‖cavg V.support (Signal.amplitude D (a ∘ R.R.site) g.X g.Z j)‖) := hact
  obtain ⟨hrow,hδ⟩ := Finset.mem_filter.mp hact'
  have hmode := D.modes u hrow
  have hbill : BillTest A.total bm (DJ.modeValue g u (D.T u)) :=
    mode_bill hbm hF hmode hβ0 hβ g
  have hmean : δ ≤ ‖cavg V.support
      (fun z => ((a (R.R.site z) : ℝ) : ℂ) * DJ.modeValue g u (D.T u) z)‖ := hδ
  have hu0R := hu0 R hR
  have hpos : u₀ R < ‖cavg V.support
      (fun z => ((a (R.R.site z) : ℝ) : ℂ) * DJ.modeValue g u (D.T u) z)‖ := by
    linarith only [hmean,hsmall,hu0R]
  obtain ⟨i,hi⟩ := hs R hR V hV d' k' F u (D.T u) g hbill hpos
  refine ⟨i,fun M Q b₂ L N m m' σ hloss hb2 hJ hhalf hl hF2 hβ2 hdata hbig
    hLL hLs hLm hLq => ?_⟩
  have hW : 0 < exp (bm^10000) := exp_pos _
  have hex : δ / 2 ≤ ‖cavg V.support
      (fun z => ((a (R.R.site z) : ℝ) : ℂ) * DJ.modeValue g u (D.T u) z)‖ - u₀ R := by
    linarith only [hmean,hsmall]
  have hdiv : δ / 2 / exp (bm^10000) ≤
      (‖cavg V.support
        (fun z => ((a (R.R.site z) : ℝ) : ℂ) * DJ.modeValue g u (D.T u) z)‖ - u₀ R) /
        exp (bm^10000) := div_le_div_of_nonneg_right hex hW.le
  exact hi M Q b₂ L N m m' σ (lt_of_lt_of_le hloss hdiv) hb2 hJ hhalf hl hF2
    (mode_raise hmode hβ0 hβ2) hdata (hbig.trans (by linarith only [hdiv])) hLL hLs hLm hLq

end chart

section atlas
variable {δ₀ : ℝ} (S : Atlas p w U) (call : Call p C δ₀ w t I f U) (y : Center U)

/-- DS section 2 for the active rows on the box of the kept variables, for
the actual sampling rule and a real function bounded by one on the sites. -/
theorem active_factor {bm : ℝ} (hb : budget p w ≤ bm) (hE : bm^10000 ≤ E p)
    (hbm : (10:ℝ)^600 ≤ bm) (a : Pt I.n → ℝ) (ha : ∀ x ∈ I.sites, |a x| ≤ 1) :
    ActiveFactors (A := (S.actualDensities call).atlas y) (S.draw call y) bm a :=
  active_factor_chart hbm (kept_factor S call y hb hE (fun x => ((a x : ℝ) : ℂ))
    (fun x hx => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact ha x hx))

end atlas

end DX
end FourTerm
