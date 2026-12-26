module

public import FourTermBound.DVCXOthers
public import FourTermBound.DVCXWeighted

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {s ε X : ℝ}

variable {i : Fin a} {z u : ℝ}

lemma var_count (hx : 100 ≤ X) (hd : (a:ℝ)+b ≤ X) (i : Fin a) :
    let n := Projection.degree (Fintype.card (Others i b))
    (2:ℝ)^(n+n) ≤ exp (8*X) := by
  intro n
  have ht : (n:ℝ) ≤ 4*X := by
    have hc : Fintype.card (Others i b) ≤ a+b := by rw [card_others]; omega
    have hh : (Fintype.card (Others i b):ℝ) ≤ X :=
      (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_add]; exact hd)
    unfold n Projection.degree
    push_cast
    linarith only [hh,hx]
  have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  apply (pow_le_pow_left₀ (by norm_num) he (n+n)).trans
  rw [← Real.exp_nat_mul,exp_le_exp,Nat.cast_add]
  linarith only [ht]

lemma var_majorant (hx : 100 ≤ X) : exp X * exp X * exp X * exp (8*X) * exp (X^2) ≤ fee X := by
  rw [fee,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [power_step hx (by decide : 2 < 3),le_self_pow₀
    (by linarith only [hx] : 1 ≤ X) (by decide : (2:ℕ) ≠ 0),hx]

lemma price_loss {n : ℕ} (hx : 100 ≤ X) (hm : (m:ℝ) ≤ X)
    (hv : (2:ℝ)^(n+n) ≤ exp (8*X)) (hu : 0 < u) :
    exp (X^2)*u * (m*(m*(2*2*2^(n+n)))) ≤ fee X*u := by
  have he : (m:ℝ) ≤ exp X := by linarith only [hm,add_one_le_exp X]
  have hc : (2:ℝ)*2 ≤ exp X := by linarith only [hx,add_one_le_exp X]
  rw [show exp (X^2)*u * (m*(m*(2*2*2^(n+n)))) =
    m*(m:ℝ)*(2*2)*2^(n+n)*exp (X^2)*u by ring]
  apply mul_le_mul_of_nonneg_right _ hu.le
  apply le_trans _ (var_majorant hx)
  gcongr

end CX
end FourTerm
