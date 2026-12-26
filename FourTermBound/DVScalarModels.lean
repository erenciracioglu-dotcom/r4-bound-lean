module

public import FourTermBound.DVPairModel
public import FourTermBound.DVRealTransfer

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

variable {A : Chart p w U}

namespace LiftLaw

/-- DP (1)–(3) at j=1, with an explicit function bounding the
pointwise supremum before taking the expectation over paths. -/
def ScalarModels (Q : Rule (Drawn A)) (b : ℝ) : Prop :=
  ∀ g : Pt I.n → ℂ, (∀ x ∈ I.sites, ‖g x‖ ≤ 1) →
    ∃ (m : Pt I.n → ℂ) (u : Drawn A → ℝ),
      Mixture A (b^10000) (exp (b^10000)) m ∧
      (∀ τ, Twist A b τ → ‖cavg I.sites (fun x => τ x * (g x-m x))‖ ≤ exp (-(b^2))) ∧
      Q.apply u ≤ exp (-(b^2)) ∧
      ∀ R ∈ Q.nodes, ∀ V, DI.Slice b A.box V →
        ‖cavg V.support (fun z => g (R.R.site z)-m (R.R.site z))‖ ≤ u R

end LiftLaw

namespace Atlas
open LiftLaw DP
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

theorem scalar_models (hb : budget p w ≤ b) (hE : b^10000 ≤ E p) :
    ScalarModels (S.draw call y) b := by
  intro g hg
  have hr (x) (hx : x ∈ I.sites) : |(g x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hg x hx)
  have hi (x) (hx : x ∈ I.sites) : |(g x).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (hg x hx)
  let A := (S.actualDensities call).atlas y
  obtain ⟨X⟩ := scalar_exists A b hr
  obtain ⟨Y⟩ := scalar_exists A b hi
  have hl := S.reference.big.trans ((budget_ge p w).trans hb)
  obtain ⟨u,hu,h₁⟩ := S.model_on_atoms call y hb hE hr X
  obtain ⟨v,hv,h₂⟩ := S.model_on_atoms call y hb hE hi Y
  refine ⟨pairModel X Y,fun Q => u Q + v Q,complex_mixture X Y hl,
    fun _ ht => complex_ambient X Y hl ht,?_,?_⟩
  · rw [Rule.add]
    exact (add_le_add hu hv).trans (sum_errors hl (by decide) (by decide))
  intro R hR V hV
  exact (complex_slice X Y R V).trans (add_le_add (h₁ R hR V hV) (h₂ R hR V hV))

end Atlas
end DN

end FourTerm
