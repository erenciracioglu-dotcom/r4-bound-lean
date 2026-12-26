module

public import FourTermBound.DVLeftBound
public import FourTermBound.DVCXPush

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
variable {d k : ℕ} {F : Test d k} {B : ℝ}

lemma Law.prod_zero (G : Law d k) (g : Vec d × Vec k) : G.prod g 0 = g := by
  simp [Law.prod,Law.cross_zero]

lemma bounded_norm (x : Vec d) : Bounded x ‖x‖ := by
  intro i
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm _ i

lemma Data.read_dist (h : Data F B) (x y : Vec d × Vec k) :
    dist (F.read y) (F.read x) ≤ leftPrice B ‖x.1‖ * dist y x := by
  rw [dist_comm,Real.dist_eq,dist_comm,dist_eq_norm]
  have hb := bounded_norm (x.1-y.1)
  have hc := bounded_norm (x.2-y.2)
  have ht := h.left x y 0 (norm_nonneg _) (bounded_norm x.1) (norm_nonneg (x-y))
    (fun i => (hb i).trans (le_max_left _ _)) (fun j => (hc j).trans (le_max_right _ _))
  simpa only [Law.prod_zero] using ht

lemma Data.continuous (h : Data F B) : Continuous F.read := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε he
  have hp : 0 < leftPrice B ‖x.1‖ := by unfold leftPrice; positivity
  refine ⟨ε / leftPrice B ‖x.1‖,div_pos he hp,fun {y} hy => ?_⟩
  exact (h.read_dist x y).trans_lt ((lt_div_iff₀' hp).mp hy)

lemma Law.cont_prod (G : Law d k) : Continuous (Function.uncurry G.prod) := by
  unfold Function.uncurry Law.prod Law.cross
  fun_prop

end FourTerm
