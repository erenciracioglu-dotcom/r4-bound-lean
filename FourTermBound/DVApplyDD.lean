module

public import FourTermBound.DVRecoverFactor
public import FourTermBound.DVProductBudget

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

open Split

theorem Factorization.mode (ha : Factorization D) : ModeFactor D := by
  intro J N b hb hd hs hl n d k F u T g H v V P hf ht hh hv hr he
  have hm := dims hb hf hh
  have hp := (local_product ht hv).compact (product_budget hb hm)
  have hq := bounded_law hb hf hh ht hr
  have hc : exp (-(b^291)) ≤ ‖cavg J.sites (fun y =>
      reading (cut (Split.product T V)) (law F u H.F v) (slope g H.g P y + offset g H.g P)
        (phase g H.g P u v y))‖ := by
    simpa only [Split.exact g H.g P ht hv,DG.probeAverage] using he
  exact (ha J N b hb hd hs hl _ _ _ _ _ _ hm hq (phase_poly g H.g P u v) hp hc).elim
    return_factor

theorem Factorization.scalar (ha : Factorization D) (hg : DG.QuadraticSampling D) :
    ScalarInput D := ha.mode.scalar hg

end DD
end FourTerm
