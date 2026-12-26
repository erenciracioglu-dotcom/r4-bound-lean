module

public import FourTermBound.DVForecastClose

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] B P T rank
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

variable {n : ℕ} {x : ℝ}

def eta (x : ℝ) := exp (-(x^30))

def height (r : Vec n) (c : ℝ) (y : Vec n) := c + ∑ i, r i * y i

/-- Two signed affine inequalities for each solved spatial pivot. -/
structure Walls (n : ℕ) (x : ℝ) where
  h : ℕ
  size : h ≤ 2*n
  row : Fin h → Vec n
  c : Fin h → ℝ
  norm : ∀ j, ∑ i, |row j i| ≤ exp (x^13)
  live : ∀ j, ∃ i, 1 ≤ 2*(n:ℝ) * |row j i|

lemma height_lip {r : Vec n} {L : ℝ} (c : ℝ) (hn : ∑ i, |r i| ≤ L) :
    Lip (height r c) L := by
  intro y z s hs h
  rw [height,height,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hn hs)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

lemma wall_price {h : ℕ} (hx : 100 ≤ x) (hh : (h:ℝ) ≤ 2*x) :
    (h:ℝ)*(exp (x^30)*exp (x^13)) ≤ exp (x^32) := by
  have h₀ : 1 ≤ x := by linarith only [hx]
  apply (mul_le_mul_of_nonneg_right (hh.trans ((le_add_of_nonneg_right zero_le_one).trans
    (add_one_le_exp _))) (by positivity : 0 ≤ exp (x^30)*exp (x^13))).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [power_step hx (by decide : 30 < 32),le_self_pow₀ h₀ (by decide : (30:ℕ) ≠ 0),
    pow_le_pow_right₀ h₀ (by decide : 13 ≤ 30),hx]

namespace Walls
variable (A : Walls n x)
def valid (y : Vec n) := ∀ j, 0 ≤ height (A.row j) (A.c j) y
def edge (y : Vec n) := ∃ j, |height (A.row j) (A.c j) y| ≤ eta x
def step (j : Fin A.h) (y : Vec n) := clip (exp (x^30)*height (A.row j) (A.c j) y)

lemma step_lip (j : Fin A.h) : Lip (A.step j) (exp (x^30)*exp (x^13)) := by
  intro y z s hs h
  apply (clip_lip _ _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (exp_pos _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (height_lip _ (A.norm j) y z s hs h) (exp_pos _).le

def ramp (hx : 100 ≤ x) (hn : (n:ℝ) ≤ x) : Ramp n x where
  val y := ∏ j, A.step j y
  cap _ := prod_cap _ _ fun _ => clip_cap _
  lip := by
    intro y z s hs h
    have hh : (A.h:ℝ) ≤ 2*x := by
      have ht : (A.h:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast A.size
      linarith only [ht,hn]
    exact (lip_product A.step (fun _ _ => clip_cap _) A.step_lip y z s hs h).trans
      (mul_le_mul_of_nonneg_right (wall_price hx hh) hs)

lemma ramp_zero (hx : 100 ≤ x) (hn : (n:ℝ) ≤ x) {y : Vec n} (h : ¬ A.valid y) :
    (A.ramp hx hn).val y = 0 := by
  unfold valid at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact prod_eq_zero (mem_univ j) (clip_zero (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hj.le))

lemma ramp_one (hx : 100 ≤ x) (hn : (n:ℝ) ≤ x) {y : Vec n} (h : A.valid y) (he : ¬ A.edge y) :
    (A.ramp hx hn).val y = 1 := by
  change (∏ j, A.step j y) = 1
  apply prod_eq_one
  intro j _
  unfold step
  apply clip_one
  have hh := lt_of_not_ge (show ¬ |height (A.row j) (A.c j) y| ≤ eta x from fun h' => he ⟨j,h'⟩)
  rw [abs_of_nonneg (h j),eta,exp_neg,← one_div,div_lt_iff₀' (exp_pos _)] at hh
  exact hh.le

end Walls
end DT
end FourTerm
