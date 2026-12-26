module

public import FourTermBound.DVDNCard
public import FourTermBound.DVDNCollision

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

namespace Chart
variable (A : Chart p w U)

/-- A union over all ordered pairs is already affordable,
so no count of the difference box is needed. -/
theorem prior_failure (call : Call p C δ w t I f U) :
    (A.prior call).prob (fun u => ¬ A.injective u) ≤ exp (-(P p^10)) := by
  apply (Rule.union_bound (s:=A.box.sites ×ˢ A.box.sites) A.collide (by
    intro u _ hu
    by_contra hh
    apply hu
    intro x hx y hy he
    by_contra hn
    exact hh ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,hn,he⟩)).trans
  apply (sum_le_sum (fun z _ => A.collision call z)).trans
  rw [sum_const,nsmul_eq_mul]
  exact A.box_pair call

end Chart

/-- Spatial projection of the density bound in DN (4),
including the reciprocal of its normalizer. -/
def Dominated (call : Call p C δ w t I f U) (Q : Rule (Drawn A)) : Prop :=
  ∀ R : Inputs A → Prop, Q.prob (fun L => R L.R.inputs) ≤
    exp (P p^7)*(A.prior call).prob R

variable {Q : Rule (Drawn A)}

theorem tilted_failure (call : Call p C δ w t I f U) (hd : Dominated call Q) :
    Q.prob (fun L => ¬ A.injective L.R.inputs) ≤ exp (-(P p^7)) := by
  apply (hd (fun u => ¬ A.injective u)).trans
  apply (mul_le_mul_of_nonneg_left (A.prior_failure call) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have hp : 100 ≤ P p := by linarith only [call.high_P]
  linarith only [power_step hp (by decide : 7 < 10),pow_nonneg (by linarith only [hp] : 0 ≤ P p) 7]

lemma allowance (call : Call p C δ w t I f U) : exp (-(P p^7)) ≤ δ*t/8 := by
  apply le_trans _ call.forecast.density
  rw [exp_le_exp,neg_le_neg_iff]
  exact (p_square call.forecast.large).trans ((call.power_P (by decide)).trans
    (le_self_pow₀ (by linarith only [call.high_P]) (by decide)))

end DN
end FourTerm
