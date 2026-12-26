module

public import FourTermBound.DVTestWeights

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

variable (hR : 100 ≤ R)

include hR
lemma undo (G : Law d k) (x z : Point d k) :
    mass G R x * basis G R z x = bump G R z x := by
  rw [basis,mul_div_cancel₀ _ (mass_pos hR).ne']

lemma basis_move (hz : z ∈ centers d k R) :
    error R * |basis G R z x - basis G R z y| ≤
      (1 + (centers d k R).card) * rho G R x y := by
  have hv := basis_range (G:=G) (x:=y) hR hz
  have he : mass G R x * (basis G R z x - basis G R z y) =
      (bump G R z x - bump G R z y) - (mass G R x - mass G R y) * basis G R z y := by
    rw [mul_sub,sub_mul,undo hR,undo hR]
    ring
  apply (mul_le_mul_of_nonneg_right (lower_mass (G:=G) (x:=x) hR) (abs_nonneg _)).trans
  rw [← abs_of_pos (mass_pos (G:=G) (x:=x) hR),← abs_mul,he,add_mul,one_mul]
  apply (abs_sub _ _).trans
  refine add_le_add (bump_move _) ?_
  rw [abs_mul,abs_of_nonneg hv.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans mass_move

lemma fee (hd : (d:ℝ) ≤ R) (hk : (k:ℝ) ≤ R) :
    (1+(centers d k R).card) * exp R ≤ error R * exp (R^5) := by
  have hp : 1 ≤ exp (R^4) := one_le_exp (by positivity)
  have h₂ : 2 ≤ exp R := by linarith only [add_one_le_exp R,hR]
  have hh : 1+((centers d k R).card:ℝ) ≤ exp R * exp (R^4) := by
    linarith only [card_centers hR hd hk,hp,mul_le_mul_of_nonneg_right h₂ (exp_pos (R^4)).le]
  apply (mul_le_mul_of_nonneg_right hh (exp_pos R).le).trans
  rw [error,← exp_add,← exp_add,← exp_add,exp_le_exp]
  have hs : R ≤ R^4 := le_self_pow₀ (by linarith only [hR]) (by decide)
  have ht := mul_le_mul_of_nonneg_right hR (show 0 ≤ R^4 by positivity)
  linarith only [hs,ht,hR]

lemma basis_lip (hd : (d:ℝ) ≤ R) (hk : (k:ℝ) ≤ R)
    (hz : z ∈ centers d k R) (hr : 0 ≤ r) (he : rho G R x y ≤ exp R * r) :
    |basis G R z x - basis G R z y| ≤ exp (R^5)*r := by
  apply le_of_mul_le_mul_left _ (show 0 < error R from exp_pos _)
  apply (basis_move hR hz).trans
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+((centers d k R).card:ℝ))).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fee hR hd hk) hr

end DI.Cover
end FourTerm
