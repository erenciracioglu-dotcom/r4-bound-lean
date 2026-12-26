module

public import FourTermBound.DVPhysicalBand

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS

namespace Products
variable (D : Products p a l) (J : Band b l)

def onBand (hp : 100 ≤ B p) (hb : B p ≤ b) :
    DR.Pairs a (realPairs p) l (exp (-(5*b))) where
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
    have he := div_le_div_of_nonneg_right (exp_monotone (neg_le_neg hb)) (by norm_num : (0:ℝ) ≤ 2)
    rw [abs_mul,abs_mul,abs_of_pos (J.pos _),abs_of_pos (J.pos _)]
    refine (scale_cost (hp.trans hb)).trans ?_
    exact mul_le_mul (mul_le_mul (he.trans (D.size i j).1) (J.lo _) (exp_pos _).le
      (abs_nonneg _)) (J.lo _) (exp_pos _).le (mul_nonneg (abs_nonneg _) (J.pos _).le)

theorem mapped (hp : 100 ≤ B p) (hb : B p ≤ b) (x : Vec l) :
    (D.onBand J hp hb).out x = D.out (J.param x) := by
  funext i
  simp only [DR.Pairs.out,DR.Pairs.slope,onBand,out,Band.param,add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

end Products

lemma empty_group (C : ℕ) (t : ℝ) : GroupSize C t 0 0 := by
  have hl : 2 ≤ complexity t := le_max_left _ _
  have hh : 0 ≤ log (2*complexity t) := log_nonneg (by linarith only [hl])
  unfold GroupSize fmt
  constructor <;> rw [Nat.cast_zero] <;> positivity

theorem Chart.real_size (A : Chart p w U) (call : Call p C δ w t I f U) :
    RealSize p A.a := by
  refine ⟨A.big,(Nat.cast_le.mpr A.outputs).trans call.capacity,?_⟩
  have hh := (call.forecast.labels A.a _ _ _ A.outputs A.inputs (empty_group C t)).2.1
  simp only [zero_mul,add_zero] at hh
  have ht := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) A.a
  omega

end DN
end FourTerm
