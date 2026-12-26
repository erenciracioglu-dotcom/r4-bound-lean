module

public import FourTermBound.DVSeriesFaces
public import FourTermBound.DVSeriesModulus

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
variable {j n l m q L : ℕ} {a b t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {ι : Type} [Fintype ι]

namespace Bundle
variable {P : Bundle ι j} {z x : Words ι j}

lemma phase_sum (P : Bundle ι j) (x : Words ι j) (f : Face j → Words ι j) :
    P.phaseAt x (∑ s, f s) = ∏ s, P.phaseAt x (f s) := by
  simp only [phaseAt,osc,Finset.sum_apply,map_sum,← sum_neg_distrib,wave.sum]
  rw [prod_comm]

lemma word_bound (hj : j ≤ 3) {v : Face j → ℤ} (hS : 0 ≤ S)
    (h : ∀ s, |(v s:ℝ)| ≤ S) (k : Pos j) :
    |(extract v k:ℝ)| ≤ 32*S := by
  simp only [extract,Int.cast_sum,Int.cast_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul]
  apply (sum_le_sum fun s _ =>
    mul_le_mul (sign_bound k s) (h s) (abs_nonneg _) (by norm_num)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  have ht : Fintype.card (Face j) ≤ 8 := by
    rw [Fintype.card_finset,Fintype.card_fin]
    interval_cases j <;> decide
  have ht' : (Fintype.card (Face j):ℝ) ≤ 8 := by exact_mod_cast ht
  apply (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 4*S)).trans
  exact le_of_eq (by ring)

end Bundle
end Series
end Cubes
end FourTerm
