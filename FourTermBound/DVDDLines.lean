module

public import FourTermBound.DVDDCompleted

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

open Matrix
namespace Volume
variable {W : Fin (J.n+d) → Twin J.n d} {v : Twin J.n d} {i j : Fin (J.n+d)}
  {ω : Vec (J.n+d)} {s : ℝ}

variable {S : Finset (Fin (J.n+d))} {K : ℝ}

def line (W : Fin (m+d) → Twin m d) (S : Finset (Fin (m+d))) (A : Line m d) :
    Line m d :=
  A - (discard W S).toAddMonoidHom.comp (graph A)

lemma line_at (A : Line J.n d) (t : Pt J.n) :
    line W S A t = A t - discard W S (asReal t,A t) := rfl

lemma rational_map (A : Line m d) (hp : 0 < q) (hb : (q:ℝ) ≤ exp L)
    (he : ∀ t, ∃ z, (q:ℝ) • A t = asReal z) : RationalAt L A := by
  have hh (t) : ∃ z, ((q:ℝ) • extend A) (asReal t) = asReal z := by
    simpa only [LinearMap.smul_apply,extend_at] using he t
  obtain ⟨Y,hY⟩ := Phase.additive_lift _ hh
  refine ⟨q,hp,hb,Y,fun x => ?_,fun _ x y h => Phase.respects Y h⟩
  ext i
  have hv := congrFun (hY x) i
  simp only [LinearMap.smul_apply,extend_at,Pi.smul_apply,smul_eq_mul,asReal] at hv
  rw [DQ.frac,eq_div_iff (by positivity : (q:ℝ) ≠ 0),mul_comm]
  exact hv

namespace Completed
variable (h : Completed J X W ω S K L)
include h

lemma line_mem (A : Line J.n d) (y : Pt J.n) : graph (line W S A) y ∈ plane W S :=
  project_mem h.family.nonzero (graph A y) (fun _ hi => h.vertical_rows hi)

lemma line_rat : RationalAt (L+L) (line W S 0) := by
  obtain ⟨q,hq,hb,he⟩ := h.denom
  apply rational_map _ hq hb
  intro t
  obtain ⟨z,hz⟩ := he t 0
  refine ⟨-z,?_⟩
  simp only [line_at,AddMonoidHom.zero_apply,zero_sub,smul_neg]
  simp only [lattice,asReal_zero] at hz
  rw [hz]
  exact funext fun _ => (Int.cast_neg _).symm

lemma line_slow : Slow J (L+L) (X-line W S X : Line J.n d) := by
  intro x hx
  rw [AddMonoidHom.sub_apply,line_at,sub_sub_cancel]
  apply h.discarded
  have he : Slow J 0 (X-X : Line J.n d) := by
    intro _ _ _
    simp
  change Tube J X (graph X x) 1
  simpa only [exp_zero] using Tube.section_at he le_rfl hx

end Completed

end Volume

end DD
end FourTerm
