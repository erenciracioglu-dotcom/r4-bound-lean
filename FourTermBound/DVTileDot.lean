module

public import FourTermBound.DVTileLaw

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

lemma inner_abs (hu : Bounded u s) (hv : Bounded v t) (ht : 0 ≤ t) :
    |inner u v| ≤ (d:ℝ)*(s*t) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hi (i : Fin d) : |u i*v i| ≤ s*t := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hu i) ht)
  exact (sum_le_sum (s:=univ) (fun i _ => hi i)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

lemma inner_lip (hu : Bounded u 10) (hz : Bounded z 10)
    (hy : Bounded (u-v) r) (hw : Bounded (y-z) r) (hr : 0 ≤ r) :
    |inner u y-inner v z| ≤ 20*d*r := by
  rw [show inner u y-inner v z = inner u (y-z) + inner (u-v) z by
    simp only [inner,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib];ring]
  apply (abs_add_le _ _).trans
  exact (add_le_add (inner_abs hu hw hr)
    (inner_abs hy hz (by norm_num))).trans_eq (by ring)

lemma index_bound (hu : Bounded u 10) (hx : Bounded (u-asReal p) L) :
    Bounded (asReal p) (10+L) := by
  intro i
  have hs := abs_le.mp (hx i)
  have hh := abs_le.mp (hu i)
  rw [Pi.sub_apply] at hs
  rw [abs_le]
  constructor <;> linarith only [hh,hs]

lemma index_lip (hu : Bounded u 10) (hx : Bounded (u-asReal p) L)
    (hw : Bounded (y-z) r) (hr : 0 ≤ r) :
    |inner (asReal p) y - inner (asReal p) z| ≤ d*((10+L)*r) := by
  simpa only [inner,Pi.sub_apply,mul_sub,sum_sub_distrib] using
    inner_abs (index_bound hu hx) hw hr

end DG.Tile
end FourTerm
