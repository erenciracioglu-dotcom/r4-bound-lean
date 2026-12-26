module

public import FourTermBound.DVDNCubeLaw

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
open Cubes Cubes.Count
variable (H : LiftLaw A) (call : Call p C δ w t I f U) {j : ℕ}
  {X : Cubes.Data A.total j}
variable {g : Face j → Pt I.n → ℂ} {V : Progressions A.total}
  {D : Products p A.a (DS.rest p A.a)}

def score (V : Progressions A.total) (g : Face j → Pt I.n → ℂ) :=
  (H.law call).capply fun M => cavg (cubes j V) fun X =>
    ∏ s, g s (M.R.site (point (rows X) s))

lemma score_eq (V : Progressions A.total) (g : Face j → Pt I.n → ℂ) :
    H.score call V g = cavg (cubes j V) (fun X => H.average call (rows X) g) := by
  exact (H.law call).cavg_comm (cubes j V) (fun X M => ∏ s, g s (M.R.site (point (rows X) s)))

def computed (D : Products p A.a (DS.rest p A.a)) (hj : j ≤ 3) (b : ℝ)
    (g : Face j → Pt I.n → ℂ) (Φ : Table A.total j → A.Coeff → ℝ)
    (X : Table A.total j) : ℂ :=
  if (A.layout D hj).Good hj b X then model call (rows X) g (Φ X) else 0

def FiberData (H : LiftLaw A) (D : Products p A.a (DS.rest p A.a))
    (hj : j ≤ 3) (b : ℝ) (V : Progressions A.total) (Φ : Table A.total j → A.Coeff → ℝ) :=
  ∀ X ∈ cubes j V, (A.layout D hj).Good hj b X →
    DM.Cube.FiberMean (hom (rows X)) H.density (Φ X)

def flag (h : Prop) : ℝ := if h then 1 else 0

theorem estimate {Φ : Table A.total j → A.Coeff → ℝ} (hj : j ≤ 3)
    (hv : DI.Slice b A.box V) (hf : H.FiberData D hj b V Φ)
    (hg : ∀ s x, ‖g s x‖ ≤ 1) (X : Table A.total j) (hx : X ∈ cubes j V) :
    ‖H.average call (rows X) g - computed call D hj b g Φ X‖ ≤
      flag (¬ (A.layout D hj).Good hj b X) + 2*tol p := by
  unfold flag
  by_cases hh : (A.layout D hj).Good hj b X
  · rw [computed,ite_eq_left hh,ite_eq_right (not_not.mpr hh),zero_add]
    exact H.cube_fiber call hj (fun s => hv.subset (mem_cubes.mp hx s))
      (full_of_select hh.2.1) (hf X hx hh) hg
  rw [computed,ite_eq_right hh,sub_zero,ite_eq_left hh]
  exact (H.average_cap call (rows X) hg).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (exp_pos _).le))

theorem first_reduction {Φ : Table A.total j → A.Coeff → ℝ} (hj : j ≤ 3)
    (hv : DI.Slice b A.box V) (hb : B p ≤ b) (hb' : b^3 ≤ P p)
    (hf : H.FiberData D hj b V Φ) (hg : ∀ s x, ‖g s x‖ ≤ 1) :
    ‖H.score call V g - cavg (cubes j V) (computed call D hj b g Φ)‖ ≤ exp (-3*b) + 2*tol p := by
  rw [H.score_eq,← cavg.sub]
  apply (cavg.norm_le_avg _ _).trans
  apply (avg.mono (H.estimate call hj hv hf hg)).trans
  rw [avg.add,avg.const (present j V)]
  exact add_le_add_left (A.good_cubes D call hj hv hb hb') _

end LiftLaw
end DN
end FourTerm
