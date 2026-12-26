module

public import FourTermBound.DVDNBaseLaw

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

lemma box_card (call : Call p C δ w t I f U) :
    (A.box.sites.card:ℝ) ≤ exp (P p^4) := by
  have ht : (A.total:ℝ) ≤ B p := A.parameters.dim call
  have hh := call.high_P
  have hp : 100 ≤ P p := by linarith only [hh]
  rw [A.box.card,Nat.cast_prod]
  apply (Smoothing.prod_mono univ (fun i => (A.sides i:ℝ)) (fun _ => (T p:ℝ)^1000)
    (fun _ => by positivity) A.upper_side).trans
  rw [prod_const,card_univ,Fintype.card_fin,← time_eq,← exp_nat_mul,← exp_nat_mul,
    exp_le_exp,Nat.cast_ofNat]
  have hm : (A.total:ℝ)*P p ≤ P p^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (ht.trans call.B_P) (by linarith only [hh])
  linarith only [hm,power_step hp (by decide : 2 < 3),power_step hp (by decide : 3 < 4),
    sq_nonneg (P p)]

lemma box_pair (call : Call p C δ w t I f U) :
    ((A.box.sites ×ˢ A.box.sites).card:ℝ)*exp (-(P p^12)) ≤ exp (-(P p^10)) := by
  rw [card_product,Nat.cast_mul]
  have hh := call.high_P
  have hp : 100 ≤ P p := by linarith only [hh]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (A.box_card call) (A.box_card call) (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [power_step hp (by decide : 10 < 12),
    pow_le_pow_right₀ (by linarith only [hp] : 1 ≤ P p) (by decide : 4 ≤ 10),
    show 0 ≤ P p^4 by positivity]

end Chart
end DN
end FourTerm
