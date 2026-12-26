module

public import FourTermBound.DVTestDistance

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Cover
variable {d k n : ℕ} {R b r : ℝ} {F : Test d k}

variable {G : Law d k} {x y z : Point d k}

lemma rho_zero {x : Point d k} (h : ∀ F : Test d k, F.G = G → Data F R →
    F.read x = F.read y) : rho G R x y = 0 := by
  apply le_antisymm _ rho_nn
  apply rho_le le_rfl
  intro F hg hf
  rw [h F hg hf,sub_self,abs_zero]

lemma same_rho (hx : rho G R x y = 0) (z : Point d k) : rho G R x z = rho G R y z :=
  sub_eq_zero.mp (abs_nonpos_iff.mp ((compare z).trans hx.le))

lemma invariant (G : Law d k) (x z : Point d k) (u : Pt d) (v : Pt k) :
    rho G R (G.prod x (asReal u,asReal v)) z = rho G R x z := by
  apply same_rho
  apply rho_zero
  intro F hg _
  rw [← hg]
  exact F.read_inv _ _ _

lemma small_rep (G : Law d k) (x : Point d k) :
    ∃ y : Point d k, Bounded y.1 1 ∧ Bounded y.2 1 ∧
      ∀ (R : ℝ) z, rho G R x z = rho G R y z := by
  obtain ⟨u,hu⟩ := floor_reduce x.1
  obtain ⟨v,hv⟩ := floor_reduce (x.2 + G.cross x.1 (asReal u))
  refine ⟨G.prod x (asReal u,asReal v),hu,?_,fun _ _ => (invariant G _ _ _ _).symm⟩
  change Bounded (x.2+asReal v+G.cross x.1 (asReal u)) 1
  rwa [add_right_comm]

lemma short (hr : 0 ≤ r) (hx : Bounded x.1 1) (hz : Bounded x.2 1)
    (hu : Bounded (x.1-y.1) r) (hv : Bounded (x.2-y.2) r) :
    rho G R x y ≤ exp R * r :=
  rho_le (mul_nonneg (exp_pos _).le hr) fun _ _ hf => hf.near_unit hx hz hr hu hv

lemma lip (hr : 0 ≤ r) (hx : Bounded x.1 10) (hy : Bounded y.1 10)
    (hz : Bounded x.2 10) (hw : Bounded y.2 10)
    (hu : Bounded (x.1-y.1) r) (hv : Bounded (x.2-y.2) r) :
    rho G R x y ≤ exp R * r :=
  rho_le (mul_nonneg (exp_pos _).le hr) fun _ _ hf => hf.lip _ _ _ _ _ hr hx hy hz hw hu hv

end DI.Cover
end FourTerm
