module

public import FourTermBound.DVSwapDraw
public import FourTermBound.DVWordLaw
public import FourTermBound.DVSheetBump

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

variable {z z' : Pos j → ℝ} {r : ℝ}


open Function
variable {h : ℝ}

lemma bump_extended (hp : 0 < h) (g : ℤ → ℝ) :
    ∑ x ∈ FiberSum.interval (3*h), tent h x * g x = ∑ x ∈ Bump.interval h, tent h x * g x := by
  refine (sum_subset ?_ ?_).symm
  · intro x hx
    exact (int_mem x).mpr (by linarith only [(Bump.mem _).mp hx,hp])
  intro x _ hx
  rw [Bump.mem,not_le] at hx
  rw [tent_off hp hx.le,zero_mul]

lemma bump_exact (hp : 0 < h) (g : ℤ → ℝ) :
    ∑ x ∈ FiberSum.interval (3*h), Offset.weight h 0 h x * g x =
      (Bump.law hp).apply g := by
  have he : Offset.norm h 0 h = Bump.mass h := by
    simpa only [Offset.norm,sub_zero,Bump.mass,mul_one] using bump_extended hp (fun _ => 1)
  rw [Bump.apply_law]
  simp only [Offset.weight,he,sub_zero,div_mul_eq_mul_div,← Finset.sum_div,bump_extended hp]

variable {m' : Mono n}

theorem redraw (hB : 100 ≤ B p) (hP : E p ≤ P p) (hw : R.Wide Y)
    (hp : 0 < h) (hz : ¬ R.prominent m') (he : R.unit Y m' = h)
    (g : Word n → ℝ) :
    ∑ z ∈ R.pool Y, R.price Y z * g z =
    ∑ z ∈ R.pool Y, R.price Y z * (Bump.law hp).apply (fun x => g (update z m' x)) := by
  have hpool : R.pool Y = Fintype.piFinset (fun m => FiberSum.interval (3*R.unit Y m)) := by
    ext z
    simp only [pool,FiberSum.box_mem,Fintype.mem_piFinset,int_mem]
  rw [hpool]
  refine Eq.trans (Rule.replace_draw m' (fun m => FiberSum.interval (3*R.unit Y m))
    (R.atoms Y) (R.all_samples hB hP hw m').total g) ?_
  refine sum_congr rfl fun z _ => congrArg (fun x => R.price Y z * x) ?_
  rw [prominent,not_or] at hz
  simp only [atoms,he,center,half,hz.1,hz.2,ite_false,mul_one,mul_zero]
  exact bump_exact hp _

end CoeffRow
end DN
end FourTerm
