module

public import FourTermBound.DVTent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
open Smoothing

/-- Bounds for the two values at a comparison of radius r.
All costs are stated on a logarithmic scale. -/
structure PairBound (a r x y : ℝ) : Prop where
  left : |x| ≤ exp a
  right : |y| ≤ exp a
  change : |x-y| ≤ exp a*r

namespace PairBound
variable {a b r x y z t : ℝ} {ι : Type}

lemma increase (h : PairBound a r x y) (hr : 0 ≤ r) (hab : a ≤ b) :
    PairBound b r x y :=
  ⟨h.left.trans (exp_monotone hab),h.right.trans (exp_monotone hab),
    h.change.trans (mul_le_mul_of_nonneg_right (exp_monotone hab) hr)⟩

lemma same (hr : 0 ≤ r) (hx : |x| ≤ exp a) : PairBound a r x x :=
  ⟨hx,hx,by rw [sub_self,abs_zero]; positivity⟩

lemma multiply (h : PairBound a r x y) (g : PairBound b r z t) (hr : 0 ≤ r) :
    PairBound (a+b+1) r (x*z) (y*t) := by
  have he : 2*exp a*exp b ≤ exp (a+b+1) := by
    rw [exp_add,exp_add,mul_comm _ (exp 1),mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (by positivity)
  have ht := (show exp a*exp b ≤ 2*exp a*exp b by
    linarith only [mul_pos (exp_pos a) (exp_pos b)]).trans he
  refine ⟨by rw [abs_mul]; exact (mul_le_mul h.left g.left (abs_nonneg _) (exp_pos _).le).trans ht,
    by rw [abs_mul]; exact (mul_le_mul h.right g.right (abs_nonneg _) (exp_pos _).le).trans ht,?_⟩
  rw [show x*z-y*t = x*(z-t)+(x-y)*t by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul h.left g.change (abs_nonneg _) (exp_pos _).le)
    (mul_le_mul h.change g.right (abs_nonneg _) (by positivity))).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he hr)

lemma product {f g : ι → ℝ} (hr : 0 ≤ r) (h : ∀ i, PairBound a r (f i) (g i))
    (s : Finset ι) :
    PairBound (s.card*(a+1)) r (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    exact same hr (by simp)
  | @insert i u hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,prod_insert hi,prod_insert hi,
      show ((u.card:ℝ)+1)*(a+1)=a+u.card*(a+1)+1 by ring]
    exact (h i).multiply ih hr

lemma rescale {D Y k a l : ℝ} {f : ℝ → ℝ} (hr : 0 ≤ r)
    (hY : 0 < Y) (hD : 0 < D) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hs : Y / D ≤ exp k) (hc : ∀ u, |f u| ≤ exp a)
    (hg : ∀ u v, |f u-f v| ≤ exp a*|u-v|)
    (hm : |x-y| ≤ Y*(exp l*r)) :
    PairBound (k+a+(k+l)) r (Y / D * f (x/D)) (Y / D * f (y/D)) := by
  have hp := div_pos hY hD
  have hh (u : ℝ) : |Y/D * f u| ≤ exp (k+a+(k+l)) := by
    rw [abs_mul,abs_of_pos hp]
    apply (mul_le_mul hs (hc _) (abs_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hk,hl]
  refine ⟨hh _,hh _,?_⟩
  rw [← mul_sub,abs_mul,abs_of_pos hp,exp_add,exp_add k a,exp_add k l,mul_assoc,
    mul_assoc,mul_assoc]
  apply mul_le_mul hs _ (abs_nonneg _) (exp_pos _).le
  apply (hg _ _).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [← sub_div,abs_div,abs_of_pos hD]
  apply (div_le_div_of_nonneg_right hm hD.le).trans
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

end PairBound
end DN
end FourTerm
