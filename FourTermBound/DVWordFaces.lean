module

public import FourTermBound.DVWordOps

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Count
open Matrix DM DM.Cube Grid
variable {d n j : ℕ} {W : Kernel d}

open FiberSum.Cover
variable {X : Table n j}

variable {α β ι κ : Type} [Fintype α] [Fintype β]

def whenAt (X : Table n j) (s : Face j) := atMono (vertex (hom (rows X)) s)

lemma column_row (X : Table n j) (s : Face j) :
    (fun m => ∑ r, weights s r * quadratics X r m) = whenAt X s := by
  funext m
  exact (by_weights ((quadratics X).col m) s).trans (column_at X s m).symm

lemma sentZ (X : Table n j) (z : Mono n → ι → ℤ) (s : Face j) :
    readZ (weights s) (sendZ (quadratics X) z) = readZ (whenAt X s) z := by
  rw [combine_eq,column_row]

lemma sentR (X : Table n j) (v : Mono n → ι → ℝ) (s : Face j) :
    readR (weights s) (sendR (quadratics X) v) = readR (whenAt X s) v := by
  rw [combine_eq_real,column_row]

lemma backZ (u : Pos j → ι → ℤ) (k : Pos j) :
    readZ (Series.sign k) (fun s => readZ (weights s) u) = u k := by
  funext i
  simp only [readZ_at]
  have he := congrFun (Series.extract_result fun r => u r i) k
  have hw (s : Face j) : (∑ t, weights s t * u t i) = result (fun r => u r i) s :=
    by_weights _ _
  simp_rw [hw]
  exact he

lemma backR (u : Pos j → ι → ℝ) (k : Pos j) :
    readR (Series.sign k) (fun s => readR (weights s) u) = u k := by
  have hw (t : Pos j) : ∑ s, Series.sign k s * weights s t = unitAt t k :=
    congrFun (Series.extract_result (unitAt t)) k
  funext i
  simp only [readR_at,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,← Int.cast_mul,← Int.cast_sum,hw]
  simp [unitAt,ite_mul]

end Cubes.Count
end FourTerm
