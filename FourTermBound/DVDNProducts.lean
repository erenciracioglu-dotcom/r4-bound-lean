module

public import FourTermBound.DVRepaired

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

attribute [local irreducible] K E B P T
variable {p : ℕ} {I : Box}

variable {q : ℕ}

open Grid DT DS

variable {a l : ℕ}

/-- The constant and the designated products of DR (1), before
reindexing the long progressions. Other labels are free. -/
structure Products (p a l : ℕ) where
  row : Fin a → Fin (realPairs p) → Fin l
  col : Fin a → Fin (realPairs p) → Fin l
  rows : ∀ i j i' j', row i j = row i' j' → i = i' ∧ j = j'
  cols : ∀ i j i' j', col i j = col i' j' → i = i' ∧ j = j'
  disjoint : ∀ i j i' j', row i j ≠ col i' j'
  c : Vec a
  coeff : Fin a → Vec (realPairs p)
  small : ∀ i, |c i| ≤ exp (-B p)
  bump : ∀ i j, |coeff i j - exp (-B p)| ≤ exp (-B p)/4

namespace Products
variable (D : Products p a l) (J : LongSlice p q l)

def out (x : Vec l) (i : Fin a) :=
  D.c i + ∑ j, D.coeff i j*x (D.row i j)*x (D.col i j)

lemma size (i : Fin a) (j : Fin (realPairs p)) :
    exp (-B p)/2 ≤ |D.coeff i j| ∧ |D.coeff i j| ≤ 2*exp (-B p) := by
  have hh := abs_le.mp (D.bump i j)
  rw [abs_of_nonneg (show 0 ≤ D.coeff i j by linarith only [hh,exp_pos (-B p)])]
  constructor <;> linarith only [hh,exp_pos (-B p)]

lemma scale_cost {b : ℝ} (hb : 100 ≤ b) :
    exp (-(5*b)) ≤ exp (-b)/2*exp (-b)*exp (-b) := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
    (exp_pos _).le).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [hb]

def normalize (hb : 100 ≤ B p) : DR.Pairs a (realPairs p) l (exp (-(5*B p))) where
  row := D.row
  col := D.col
  rows := D.rows
  cols := D.cols
  disjoint := D.disjoint
  c i := D.out J.left i
  shift i j := D.coeff i j * J.width (D.row i j) * J.left (D.col i j)
  linear i j := D.coeff i j * J.left (D.row i j) * J.width (D.col i j)
  coeff i j := D.coeff i j * J.width (D.row i j) * J.width (D.col i j)
  large := by
    intro i j
    rw [abs_mul,abs_mul,abs_of_pos ((exp_pos _).trans_le (J.lo _)),
      abs_of_pos ((exp_pos _).trans_le (J.lo _))]
    refine (scale_cost hb).trans ?_
    exact mul_le_mul (mul_le_mul (D.size i j).1 (J.lo _) (exp_pos _).le (abs_nonneg _))
      (J.lo _) (exp_pos _).le (mul_nonneg (abs_nonneg _) ((exp_pos _).trans_le (J.lo _)).le)

theorem normalized (hb : 100 ≤ B p) (x : Vec l) :
    (D.normalize J hb).out x = D.out (J.param x) := by
  funext i
  simp only [DR.Pairs.out,DR.Pairs.slope,normalize,out,LongSlice.param,add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

end Products
end DN
end FourTerm
