module

public import FourTermBound.DVTestMetric
public import FourTermBound.DVMenuGrid

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Cover
variable {d k n : ℕ} {R b r : ℝ} {F : Test d k}

variable {G : Law d k} {x y z : Point d k}

open DN.Menu DQ
def centers (d k : ℕ) (R : ℝ) : Finset (Point d k) :=
  ((cube d (pieces R)).image (point R)) ×ˢ ((cube k (pieces R)).image (point R))

def error (R : ℝ) := exp (-(4*R))
variable (hR : 100 ≤ R)

include hR
lemma cover (G : Law d k) (x : Point d k) :
    ∃ z ∈ centers d k R, rho G R x z ≤ error R := by
  obtain ⟨y,hu,hv,he⟩ := small_rep G x
  have ha : 1 ≤ exp R := one_le_exp (by linarith only [hR])
  let z : Point d k := (point R (snap R y.1),point R (snap R y.2))
  refine ⟨z,mem_product.mpr ⟨mem_image_of_mem _ (snap_mem hR
    (v:=y.1) (fun i => (hu i).trans ha)),mem_image_of_mem _ (snap_mem hR
    (v:=y.2) (fun i => (hv i).trans ha))⟩,?_⟩
  rw [he]
  apply (short (exp_pos _).le hu hv (snap_error R _) (snap_error R _)).trans
  rw [error,← exp_add,exp_le_exp]
  linarith only [hR]

lemma card_centers (hd : (d:ℝ) ≤ R) (hk : (k:ℝ) ≤ R) :
    ((centers d k R).card:ℝ) ≤ exp (R^4) := by
  have hn : (centers d k R).card ≤ (pieces R)^(d+k) := by
    rw [centers,card_product,pow_add,← cube_card,← cube_card]
    exact Nat.mul_le_mul card_image_le card_image_le
  have hp : 0 < (pieces R:ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
  have hl := (ceil_log (show 1 ≤ 100*R by linarith only [hR])).2
  apply (Nat.cast_le.mpr hn).trans
  rw [Nat.cast_pow,← exp_log hp,← exp_nat_mul,exp_le_exp,Nat.cast_add]
  apply (mul_le_mul_of_nonneg_left (show log (pieces R:ℝ) ≤ 101*R from
    hl.trans (by linarith only [hR])) (by positivity : 0 ≤ (d:ℝ)+k)).trans
  have ht := mul_le_mul_of_nonneg_right (show (d:ℝ)+k ≤ 2*R by linarith only [hd,hk])
    (show 0 ≤ 101*R by linarith only [hR])
  linarith only [ht,mul_le_mul_of_nonneg_right (show 202 ≤ R^2 by nlinarith only [hR])
    (sq_nonneg R)]

end DI.Cover
end FourTerm
