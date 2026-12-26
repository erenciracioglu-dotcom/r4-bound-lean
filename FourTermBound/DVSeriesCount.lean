module

public import FourTermBound.DVArcCount

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

def mesh (j M : ℕ) := Fintype.piFinset fun _ : Pos j => grid M
def point (M : ℕ) (x : Pos j → ℤ) : Pos j → ℝ := fun i => (x i:ℝ)/M
def good (j M : ℕ) (S A : ℝ) := Fintype.piFinset fun _ : Pos j => arcs M S A

lemma good_mem {x : Pos j → ℤ} : x ∈ good j M S A ↔
    x ∈ mesh j M ∧ ∀ i, Approx S A (point M x i) := by
  simp only [good,mesh,Fintype.mem_piFinset,arcs,mem_filter,forall_and,point]

lemma good_card (hj : j ≤ 3) (ha : 100 ≤ a) (hb : 0 ≤ b)
    (hS : 1 ≤ S) (hM : 0 < M) (hD : (M:ℝ) ≤ exp (3*a^3)*S) :
    ((good j M S (exp (300*(a+b)))).card:ℝ) ≤ exp (10000*a^3+10000*b) := by
  have hs : Fintype.card (Pos j) ≤ 7 := by interval_cases j <;> decide
  have ht : (Fintype.card (Pos j):ℝ) ≤ 7 := by exact_mod_cast hs
  have ha' : a ≤ a^3 := le_self_pow₀ (by linarith) (by decide)
  have he := arc_count hS hM hD (one_le_exp (show 0 ≤ 300*(a+b) by linarith))
    (one_le_exp (by linarith))
  rw [good,Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) he _).trans
  have h15 : 15 ≤ exp a := by linarith only [ha,add_one_le_exp a]
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h15 (exp_pos _).le) (by positivity)) _).trans
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_nat_mul]
  apply exp_monotone
  push_cast
  nlinarith only [ha,ha',hb,mul_le_mul_of_nonneg_right ht
    (show 0 ≤ a+3*a^3+3*(300*(a+b)) by linarith)]

end Series
end Cubes
end FourTerm
