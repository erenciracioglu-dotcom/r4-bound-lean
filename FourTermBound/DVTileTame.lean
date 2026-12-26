module

public import FourTermBound.DVTileChange
public import FourTermBound.DVTileExpansion

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DG.Tile
variable {n k d m : ℕ} {b r L s t : ℝ} {u v y z : Vec d}
  {x x' : Vec (d+d)} {p q : Pt d}

variable {W R : Vec d → ℝ} {P : Pulse}

variable (Q : Quad d)

lemma entry (i j : Fin d) : |mat Q i j| ≤ 1 := by
  rw [mat,abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

lemma form2_bound (hu : Bounded u s) (hv : Bounded v t) (ht : 0 ≤ t) :
    |form2 Q u v| ≤ d*(d*(s*t)) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hi (i : Fin d) : |∑ j, mat Q i j*u i*v j| ≤ d*(s*t) := by
    exact inner_abs (u:=fun j => mat Q i j*u i) (fun j => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (entry Q i j)).trans (hu i)) hv ht
  exact (sum_le_sum (s:=univ) (fun i _ => hi i)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

lemma dprice (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b) :
    2*d*d ≤ exp (b/2) := by
  have hu : 12 ≤ exp (b/8) := by linarith only [hb,add_one_le_exp (b/8)]
  have ht : 3/2*d ≤ exp (b/4) := by
    rw [show b/4 = b/8+b/8 by ring,exp_add]
    linarith only [hd,add_one_le_exp (b/8),
      mul_le_mul_of_nonneg_right hu (exp_pos (b/8)).le]
  rw [show b/2=b/4+b/4 by ring,exp_add]
  linarith only [mul_self_le_mul_self (by positivity) ht,sq_nonneg (d:ℝ)]

lemma tame (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b)
    (hs : ∀ x, W x ≠ 0 → Bounded x (exp (b/2))) : Tame W (corr Q) b := by
  intro u v r hr hu hv ha
  have he : corr Q u - corr Q v = form2 Q u (u-v) + form2 Q (u-v) v := by
    simp only [corr,form2,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (form2_bound Q (hs u hu) ha hr)
    (form2_bound Q ha (hs v hv) (exp_pos _).le)).trans
  have ht := mul_le_mul_of_nonneg_right (dprice hb hd)
    (show 0 ≤ exp (b/2)*r by positivity)
  rw [← mul_assoc (exp (b/2)),← exp_add,add_halves] at ht
  linarith only [ht]

end DG.Tile
end FourTerm
