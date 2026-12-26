module

public import FourTermBound.DVDCMean
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
  {q : ℕ} {c b u v t L : ℝ} {f g : α → ℝ}

variable {d : Bool}

/-- The second choice reverses an error in the fourfold count while
keeping both of the square kernels positive. -/
def coupled (d : Bool) (u v : ℝ) :=
  if d then (3+3*u+3*v-u*v)/8 else u*v

def square (d : Bool) (u v : ℝ) := if d then 3/4 + (u*v)/4 else u*v

def side (d s : Bool) (u : ℝ) :=
  if d then 1 + (1 + (if s then √3 else -√3))/4 * (u-1) else u

lemma av_bool (f : Bool → ℝ) : av f = (f true + f false)/2 := by
  rw [av,avg,Fintype.sum_bool,card_univ,Fintype.card_bool,Nat.cast_ofNat]

lemma opposite (d : Bool) (u v : ℝ) :
    av (fun s => side d s u * side d (!s) v) = coupled d u v := by
  rw [av_bool]
  cases d <;> norm_num [side,coupled]
  linear_combination -(u-1)*(v-1)/16 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

lemma together (d : Bool) (u v : ℝ) :
    av (fun s => side d s u * side d s v) = square d u v := by
  rw [av_bool]
  cases d <;> norm_num [side,square]
  linear_combination (u-1)*(v-1)/16 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

def half (d : Bool) (s : ι → Bool) (x : ι → ℝ) := ∏ i, side d (s i) (x i)

lemma cross [DecidableEq ι] (d : Bool) (x y : ι → ℝ) :
    ∏ i, coupled d (x i) (y i) =
      av (fun s => half d s x * half d (fun i => !s i) y) := by
  simp only [half,← prod_mul_distrib]
  rw [av_product (fun i s => side d s (x i)*side d (!s) (y i))]
  simp only [opposite]

lemma positive [DecidableEq ι] (d : Bool) (x y : ι → ℝ) :
    av (fun s => half d s x * half d s y) = ∏ i, square d (x i) (y i) := by
  simp only [half,← prod_mul_distrib]
  rw [av_product (fun i s => side d s (x i)*side d s (y i))]
  simp only [together]

end DC
end FourTerm
