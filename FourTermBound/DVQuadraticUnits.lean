module

public import FourTermBound.DVQuadraticEntry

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

lemma active_equal (hf : R.Fixed X X') {m : Mono n} (hm : R.prominent m) (i : Pos j) :
    quadratics X i m = quadratics X' i m := by
  change (quadratics X).col m i = (quadratics X').col m i
  rcases hm with rfl|⟨r,rfl⟩
  · rw [quad_col,quad_col,square,AddMonoidHom.comp_apply,square,AddMonoidHom.comp_apply,
      mono,pull_tensor,pull_tensor,linear_root,linear_root]
  rw [quad_col,quad_col,square,AddMonoidHom.comp_apply,square,AddMonoidHom.comp_apply,
    mono,pull_tensor,pull_tensor,linear_var,linear_var,linear_var,linear_var,hf,hf]

lemma active_slot (hc : R.Chosen e) (he : Function.Injective e) (i : Pos j) :
    R.prominent (slot he i) := by
  rcases pos_cases i with rfl|⟨s,rfl⟩
  · exact Or.inl rfl
  exact Or.inr (R.marked hc _)

lemma same_core (hc : R.Chosen e) (he : Function.Injective e) (hf : R.Fixed X X') (Y : ℝ) :
    Split.core (slot he) (quadratics X) (R.unit Y) Y =
    Split.core (slot he) (quadratics X') (R.unit Y) Y := by
  have h : left (slot he) (quadratics X) = left (slot he) (quadratics X') := by
    ext i u
    exact R.active_equal hf (R.active_slot hc he u) i
  rw [Split.core,Split.core,h]

lemma as_scaled (hc : R.Chosen e) (he : Function.Injective e) (X : Table n j) (hY : 0 < Y) :
    Split.core (slot he) (quadratics X) (R.unit Y) Y = Cubes.Count.scaled e X (T p) := by
  rw [Split.core,quad_left]
  ext i u
  rw [scaled_apply,FiberSum.rescale,of_apply,Function.comp_apply]
  change (squareMatrix e X i u:ℝ) * R.unit Y (tag e u) / Y = _
  rcases pos_cases u with rfl|⟨s,rfl⟩
  · rw [tag_root,unit_root,ite_eq_left rfl,mul_one,mul_div_cancel_right₀ _ hY.ne']
  rw [R.pair_unit Y (R.marked hc s),ite_eq_right (root_ne _).symm]
  have ht := time_pos p
  field_simp

lemma small_change (hx : R.Fits X) (hx' : R.Fits X') (hf : R.Fixed X X')
    (hY : 0 < Y) (i : Pos j) (m : Mono n) :
    |FiberSum.rescale (quadratics X) (R.unit Y) Y i m -
      FiberSum.rescale (quadratics X') (R.unit Y) Y i m| ≤ 6*sigma p := by
  by_cases hm : R.prominent m
  · simp only [FiberSum.rescale,of_apply,R.active_equal hf hm,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (exp_pos _).le
  apply (abs_sub _ _).trans
  apply (add_le_add (R.scaled_entry hx hY i m) (R.scaled_entry hx' hY i m)).trans
  rw [amount,ite_eq_right hm]
  exact le_of_eq (by ring)

end CoeffRow
end DN
end FourTerm
