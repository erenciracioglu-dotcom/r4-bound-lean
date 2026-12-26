module

public import FourTermBound.DVCoeffRowLaw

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

open Matrix Cubes Cubes.Count FiberSum FiberSum.Split FiberSum.LinearMesh DM
variable {j : ℕ} {Y : ℝ}

namespace CoeffRow
variable (R : CoeffRow p n) {X X' : Table n j} {e : Moving j × Bool → Fin n}

lemma coefficient (hx : R.Fits X) (s : Var n) (i : Var j) :
    |(linear (rows X) (unitAt s) i:ℝ)| ≤ R.extent s := by
  cases s with
  | none =>
    rw [linear_root,extent,unitAt]
    split <;> norm_num
  | some k =>
    rw [linear_var]
    exact hx k i

lemma tensor_bound (hx : R.Fits X) (m : Mono n) (s : Tensor j) :
    |(tensor (linear (rows X) (unitAt m.val.1)) (linear (rows X) (unitAt m.val.2)) s:ℝ)| ≤
      R.length m := by
  rw [Cubes.tensor,Int.cast_mul,abs_mul]
  exact mul_le_mul (R.coefficient hx _ _) (R.coefficient hx _ _) (abs_nonneg _) (R.extent_pos _).le

lemma raw_entry (hx : R.Fits X) (i : Pos j) (m : Mono n) :
    |(quadratics X i m:ℝ)| ≤ 3*R.length m := by
  let u := tensor (linear (rows X) (unitAt m.val.1)) (linear (rows X) (unitAt m.val.2))
  have hu (s) : |(u s:ℝ)| ≤ R.length m := R.tensor_bound hx m s
  have hh : quadratics X i m = gather u i := by
    simp only [quadratics,of_apply,square,AddMonoidHom.comp_apply,mono,pull_tensor]
    rfl
  rw [hh]
  rcases i with (_|i)|q
  · exact (hu _).trans (by linarith only [R.length_pos m])
  · rw [gather,Int.cast_add,Int.cast_add]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) (hu _)).trans
    apply (add_le_add_left (add_le_add (hu _) (hu _)) _).trans
    linarith only
  rw [gather,Int.cast_add]
  exact (abs_add_le _ _).trans ((add_le_add (hu _) (hu _)).trans
    (by linarith only [R.length_pos m]))

lemma scaled_entry (hx : R.Fits X) (hY : 0 < Y) (i : Pos j) (m : Mono n) :
    |FiberSum.rescale (quadratics X) (R.unit Y) Y i m| ≤ 3 * R.amount m := by
  rw [FiberSum.rescale,Matrix.of_apply,unit,abs_div,abs_of_pos hY,abs_mul,
    abs_of_pos (div_pos (mul_pos hY (R.amount_pos m)) (R.length_pos m))]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (R.raw_entry hx i m)
    (div_pos (mul_pos hY (R.amount_pos m)) (R.length_pos m)).le) hY.le).trans
  have hm := R.length_pos m
  exact le_of_eq (by field_simp)

end CoeffRow
end DN
end FourTerm
