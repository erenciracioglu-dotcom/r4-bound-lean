module

public import FourTermBound.DVCubeProject

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
namespace Cube
open Grid
variable {κ ι : Type} [Fintype κ] {d : ℕ} {W : Kernel d} {R : κ → κ → Pt d}
  {Z : Space W κ} {v : Option ι → κ → ℤ}
variable [DecidableEq κ] [Fintype ι] {η : Option ι → κ → ℤ} {D : ℤ}

omit [DecidableEq κ] [Fintype ι] in
lemma Fixed.entry (h : Fixed Z v) (i : ι) (a c : κ → ℤ)
    (e : ∀ z, W.mem z → test R a (a-c) z = 0) :
    test R c a (cross Z (v none) (v (some i)))
    + (test R a c (cross Z (v (some i)) (v none)) +
      test R a a (cross Z (v (some i)) (v (some i)))) = 0 := by
  have eq : test R a a (cross Z (v (some i)) (v (some i))) =
      test R c a (cross Z (v (some i)) (v (some i))) := by
    rw [cross_diag]
    apply sub_eq_zero.mp
    change onLeft R a _ a - onLeft R a _ c = 0
    rw [← map_sub]
    exact (test_symm R _ _ _).trans (e _ (read_inside Z _))
  rw [eq,test_symm R a c,← add_assoc]
  exact h.paired i c a R

omit [DecidableEq κ] in
lemma Fixed.zero (h : Fixed Z v)
    (e : ∀ i : ι, ∀ z, W.mem z → test R (η (some i)) (η (some i) - η none) z = 0) :
    ∑ i, ∑ j, test R (η i) (η j) (cross Z (v i) (v j)) = 0 := by
  have he : test R (η none) (η none) (cross Z (v none) (v none)) = 0 := by
    rw [h.root]
    simp [test,rowValue]
  simp only [Fintype.sum_option,he,zero_add,← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  rw [sum_eq_single i]
  · exact h.entry i _ _ (e i)
  · intro j _ hji
    rw [h.mixed (Ne.symm hji)]
    simp [test,rowValue]
  simp

/-- Either a form vanishing identically on the cube paired with a coordinate,
or the two complementary bit forms, detects the given mode in W. -/
theorem detect (h : Fixed Z v) (η : Option ι → κ → ℤ) (hn : D ≠ 0) (he : pair R Z.val ≠ 0) :
    (∃ s t : κ, ∃ z, W.mem z ∧ test R (error v η D s) (unitAt t) z ≠ 0) ∨
    (∃ i : ι, ∃ z, W.mem z ∧ test R (η (some i)) (η (some i)-η none) z ≠ 0) := by
  by_contra! hs
  have hx : Silent W R v η D := hs.1
  have hy := hx.expand Z
  rw [h.zero hs.2] at hy
  exact mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hn)) (mul_ne_zero two_ne_zero he) hy

end Cube
end DM
end FourTerm
