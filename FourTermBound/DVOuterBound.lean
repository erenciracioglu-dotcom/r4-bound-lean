module

public import FourTermBound.DVOuter
public import FourTermBound.DVCXFormLip

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX

variable {R : RealSection O}

namespace Outer
variable (D : Outer R M)

lemma price (hx : 100 ≤ B p) {l : ℕ} (hl : (l:ℝ) ≤ B p) :
    (l:ℝ) * ((3+l)*hessianPrice p) ≤ reserveLip p ∧ hessianPrice p ≤ reserveLip p := by
  have h := lip_room hx
  have hv := power_step hx (by decide : 1 < 81)
  rw [pow_one] at hv
  have h₁ : (l:ℝ) ≤ exp (B p) := by linarith only [hl,add_one_le_exp (B p)]
  have h₂ : 3+(l:ℝ) ≤ exp (2*B p) := by linarith only [hl,hx,add_one_le_exp (2*B p)]
  rw [hessianPrice,reserveLip]
  constructor
  · apply (mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
      (by positivity) (exp_pos _).le).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hv,h,hx]
  exact exp_monotone (by linarith only [hv,h,hx])

include D in
theorem left_bound (call : Call p C δ w t I f U) (A : RealOutputs R) : R.LeftBound M := by
  have h := price call.forecast.large (length_small call S O A.size)
  refine ⟨fun e he x hx j => (D.smallX e he x hx j).trans h.2,?_⟩
  intro e he x y hx hy r hr hh
  constructor
  · intro j
    have hb (z : Vec R.ℓ) (hz : UnitBox z) :
        |(D.X j).eval (Fin.append z (D.args e))| ≤ hessianPrice p := by
      have ht := D.smallX e he z hz j
      rw [D.matchX] at ht
      exact ht
    have ha (i l : Fin R.ℓ) : |(D.X j).front.H i l| ≤ hessianPrice p := by
      rw [(D.X j).affine_front (D.affine j)]
      exact abs_zero.le.trans (exp_pos _).le
    rw [Pi.sub_apply,D.matchX,D.matchX]
    exact ((D.X j).append_lip (D.args e) hb ha x y hx hy r hr hh).trans
      (mul_le_mul_of_nonneg_right h.1 hr)
  intro j
  have hb (z : Vec R.ℓ) (hz : UnitBox z) :
      |(D.Z j).eval (Fin.append z (D.args e))| ≤ hessianPrice p := by
    have ht := D.smallZ e he z hz j
    rw [D.matchZ] at ht
    exact ht
  rw [Pi.sub_apply,D.matchZ,D.matchZ]
  exact ((D.Z j).append_lip (D.args e) hb (D.hh j) x y hx hy r hr hh).trans
    (mul_le_mul_of_nonneg_right h.1 hr)

end Outer
end DT
end FourTerm
