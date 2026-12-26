module

public import FourTermBound.DVRowHeights
public import FourTermBound.DVSelectedSolve

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {x y w : Pair d k} {H : AddSubgroup (Vec k)}
  {m q : ℕ} {G : Law d k}

variable {B : ℝ} {θ φ l u v : β → Vec m} {ok : (β → Pair d k) → Prop}

open DK Matrix
namespace Selection
variable {R : Finset (Pt m)} {S : Frame m}

lemma denominator_le (hm : (m:ℝ) ≤ B) (hg : S.good B) :
    (denominator S:ℝ) ≤ exp (4*m*B) := by
  rw [denominator_val,← sq_abs,show 4*(m:ℝ)*B = 2*m*B+2*m*B by ring,exp_add,sq]
  exact mul_self_le_mul_self (abs_nonneg _) (small_det hm hg)

lemma lift_bound (hm : (m:ℝ) ≤ B) (hg : S.good B) {y : Vec m} (hy : Bounded y r) :
    Bounded (inverse S y) (m*(exp (2*m*B)*r)) := by
  intro i
  rw [inverse_at,abs_div]
  apply (div_le_self (abs_nonneg _) (det_large _)).trans
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (j : Fin m) : |(S.M.adjugate i j:ℝ) * y j| ≤ exp (2*m*B)*r := by
    rw [abs_mul]
    exact mul_le_mul (small_adj hm hg i j) (hy j) (abs_nonneg _) (exp_pos _).le
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    sum_le_sum (s:=univ) (fun j _ => hh j)

lemma numerator_mod (S : Frame m) {p p' : Pt m} (h : Smoothing.Matches q p p') :
    Smoothing.Matches q (numerator S p) (numerator S p') := by
  intro i
  rw [numerator,numerator,← mul_sub,← sum_sub_distrib]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum (fun j _ => ?_)) _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (h j) _

lemma inv_bound (hm : (m:ℝ) ≤ B) (hg : S.good B) {y : Vec m} (hy : Bounded y (exp r)) :
    Bounded (inverse S y) (exp (B + (2*m*B+r))) := by
  intro i
  apply (lift_bound hm hg hy i).trans
  rw [exp_add,exp_add]
  exact mul_le_mul_of_nonneg_right
    (hm.trans (by linarith only [add_one_le_exp B])) (by positivity)

end Selection

end Signal
end FourTerm
