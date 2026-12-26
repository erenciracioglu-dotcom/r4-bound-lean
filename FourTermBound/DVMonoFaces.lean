module

public import FourTermBound.DVDeckSolve
public import FourTermBound.DVPolarRead
public import FourTermBound.DVSeriesFaces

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

def weights (s : Face j) (r : Pos j) := Series.evaluates s (unitAt r)

lemma by_weights (z : Pos j → ℤ) (s : Face j) :
    ∑ r, weights s r * z r = result z s := by
  have hz : z = ∑ r, z r • unitAt r := by
    funext r
    simp [unitAt,zsmul_eq_mul,mul_ite]
  change _ = Series.evaluates s z
  conv_rhs => rw [hz,map_sum]
  apply sum_congr rfl
  intro r _
  rw [map_zsmul,zsmul_eq_mul,mul_comm]
  rfl

lemma column_at (X : Table n j) (s : Face j) (m : Mono n) :
    atMono (vertex (hom (rows X)) s) m = result ((quadratics X).col m) s := by
  change _ = result (square (rows X) (mono m.val.1 m.val.2)) s
  rw [← read_square,mono_unit]
  rw [Cubes.value,← Fintype.sum_prod_type']
  simp [unitAt,atMono,ite_mul]

lemma column_extract (X : Table n j) (m : Mono n) :
    Series.extract (fun s => atMono (vertex (hom (rows X)) s) m) =
      (quadratics X).col m := by
  simp_rw [column_at]
  exact Series.extract_result _

lemma at_face (X : Table n j) (s : Face j) (a : Mono n → ℝ) :
    ∑ m, (atMono (vertex (hom (rows X)) s) m:ℝ)*a m =
      ∑ r, (weights s r:ℝ)*((real (quadratics X)).mulVec a) r := by
  simp_rw [column_at,← by_weights]
  simp only [Int.cast_sum,Int.cast_mul,sum_mul,mulVec,dotProduct,real,map_apply,mul_sum,mul_assoc]
  rw [sum_comm]
  rfl

lemma from_face (X : Table n j) (a : Mono n → ℝ) (r : Pos j) :
    ∑ s, (Series.sign r s:ℝ) * ∑ m, (atMono (vertex (hom (rows X)) s) m:ℝ)*a m =
      ((real (quadratics X)).mulVec a) r := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_mul]
  have he := congrFun (column_extract X m) r
  change ∑ s, Series.sign r s * atMono (vertex (hom (rows X)) s) m = quadratics X r m at he
  rw [← show (quadratics X r m:ℝ) =
    (∑ s, (Series.sign r s:ℝ)*(atMono (vertex (hom (rows X)) s) m:ℝ)) by exact_mod_cast he.symm]
  rfl

end Cubes.Count
end FourTerm
