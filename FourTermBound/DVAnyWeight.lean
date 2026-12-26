module

public import FourTermBound.DVComparedPair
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

namespace LiftLaw.ScalarWeight

/-- A draw-dependent upper bound valid simultaneously for any
scalar density satisfying the estimates of DR §§2–4. -/
def Compares (Q : Rule (Drawn A)) (b : ℝ) : Prop :=
  ∀ g : Pt I.n → ℂ, (∀ x ∈ I.sites, ‖g x‖ ≤ 1) →
  ∃ u : Drawn A → ℝ, Q.apply u ≤ exp (-(b^2)) ∧
    ∀ R ∈ Q.nodes, 0 ≤ u R ∧ ∀ V, DI.Slice b A.box V →
      ∀ K, Approx A b K → Direct R V b K →
        ‖sampleMean R V g - siteMean I K g‖ ≤ u R

end LiftLaw.ScalarWeight

namespace Atlas
open LiftLaw LiftLaw.ScalarWeight DP
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

theorem weight_comparison (hb : budget p w ≤ b) (hE : b^20000 ≤ E p) :
    ScalarWeight.Compares (S.draw call y) b := by
  intro g hg
  have hr (x) (hx : x ∈ I.sites) : |(g x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hg x hx)
  have hi (x) (hx : x ∈ I.sites) : |(g x).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (hg x hx)
  let A := (S.actualDensities call).atlas y
  have hl := S.reference.big.trans ((budget_ge p w).trans hb)
  have h₁ : b ≤ b^2 := le_self_pow₀ (by linarith only [hl]) (by decide)
  have he : (b^2)^10000 ≤ E p := by rw [← pow_mul]; exact hE
  obtain ⟨X⟩ := scalar_exists A (b^2) hr
  obtain ⟨Y⟩ := scalar_exists A (b^2) hi
  obtain ⟨u,hu,hX⟩ := S.model_on_atoms call y (hb.trans h₁) he hr X
  obtain ⟨v,hv,hY⟩ := S.model_on_atoms call y (hb.trans h₁) he hi Y
  let L := S.draw call y
  refine ⟨fun R => u R + v R + exp (-(b^6)),?_,?_⟩
  · have hc : L.apply (fun _ => exp (-(b^6))) ≤ exp (-(b^6)) :=
      L.cap (exp_pos _).le (fun _ _ => le_rfl)
    rw [Rule.add,Rule.add]
    rw [← pow_mul] at hu hv
    exact (add_le_add ((add_le_add hu hv).trans (sum_errors hl
      (by decide : 3 < 2*3) (by decide : 3 < 2*3))) hc).trans
      (sum_errors hl (by decide) (by decide))
  intro R hR
  have hsub (V) (hV : DI.Slice b A.box V) :
      ‖sampleMean R V (fun x => g x - pairModel X Y x)‖ ≤ u R + v R :=
    (complex_slice X Y R V).trans (add_le_add (hX R hR _ (enlarge hV h₁))
      (hY R hR _ (enlarge hV h₁)))
  have hp := (norm_nonneg _).trans (hsub _ (total_slice A.box (by linarith only [hl])))
  refine ⟨add_nonneg hp (exp_pos _).le,?_⟩
  intro V hV K hk hd
  exact (compare_pair X Y hl hk hd).trans (add_le_add_left (hsub V hV) _)

end Atlas
end DN
end FourTerm
