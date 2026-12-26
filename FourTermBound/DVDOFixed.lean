module

public import FourTermBound.DVTwists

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
variable {r : ℝ} {Φ : Table A.total j → A.Coeff → ℝ}

def inner (call : Call p C δ w t I f U) (V : Progressions A.total)
    (g : Face j → Pt I.n → ℂ) (Φ : Table A.total j → A.Coeff → ℝ) (x : LongTable A j) :=
  cavg (cubes j (actual (A:=A) V)) fun y =>
    model call (rows (combine x y)) g (Φ (combine x y))

variable {x : LongTable A j}
lemma computed_eq (hj : j ≤ 3) (h : passes D hj b x) (y : ActualTable A j) :
    computed call D hj b g Φ (combine x y) =
      model call (rows (combine x y)) g (Φ (combine x y)) := by
  rw [computed,ite_eq_left ((good_iff _ _ _ _ _).mpr h)]

lemma computed_zero (hj : j ≤ 3) (h : ¬ passes D hj b x) (y : ActualTable A j) :
    computed call D hj b g Φ (combine x y) = 0 := by
  rw [computed,ite_eq_right (mt (good_iff _ _ _ _ _).mp h)]

lemma over_long (hj : j ≤ 3) (hr : 0 ≤ r)
    (hi : ∀ x ∈ cubes j (longer (A:=A) V), passes D hj b x →
      ‖inner call V g Φ x‖ ≤ r) :
    ‖cavg (cubes j V) (computed call D hj b g Φ)‖ ≤ r := by
  rw [fix_long]
  apply cavg.norm_le (present _ _)
  intro x hx
  by_cases hh : passes D hj b x
  · simp only [computed_eq call hj hh]
    exact hi x hx hh
  simp only [computed_zero call hj hh,cavg.const (present _ _),norm_zero]
  exact hr

include call in
lemma slack (hb : B p ≤ b) (hb' : b^3 ≤ P p) :
    exp (-3*b) + 2*tol p + exp (-2*b) ≤ exp (-b) := by
  have hl := call.forecast.large.trans hb
  have he : 2*tol p ≤ exp (-2*b) := by
    apply le_trans _ (le_trans (tol_cost call) (exp_monotone _))
    · linarith only [show 0 ≤ tol p from (exp_pos _).le]
    have hu := le_self_pow₀ (by linarith only [call.high_P] : 1 ≤ P p) (by decide : (7:ℕ) ≠ 0)
    have hx := power_step hl (by decide : 1 < 3)
    rw [pow_one] at hx
    linarith only [hu,hb',hx,hl]
  have ha : 3*exp (-2*b) ≤ exp (-b) := by
    apply (mul_le_mul_of_nonneg_right
      (show 3 ≤ exp b by linarith only [hl,add_one_le_exp b]) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only
  linarith only [he,ha,exp_monotone (show -3*b ≤ -2*b by linarith only [hl])]

lemma combine_scores (hj : j ≤ 3)
    (hv : DI.Slice b A.box V) (hb : B p ≤ b) (hb' : b^3 ≤ P p)
    (hf : H.FiberData D hj b V Φ) (hg : ∀ s x, ‖g s x‖ ≤ 1)
    (hr : Tests A j b g r)
    (hi : ∀ x ∈ cubes j (longer (A:=A) V), passes D hj b x →
      ‖inner call V g Φ x‖ ≤ exp (-2*b) + exp (b^60)*r) :
    ‖H.score call V g‖ ≤ exp (-b) + exp (b^60)*r := by
  have h₁ := H.first_reduction call hj hv hb hb' hf hg
  have h₂ := over_long call hj (add_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le hr.nn)) hi
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans
    (by linarith only [slack call hb hb']))

end LiftLaw
end DN
end FourTerm
