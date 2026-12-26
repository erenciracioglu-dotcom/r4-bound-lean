module

public import FourTermBound.DVBranch
public import FourTermBound.DVClassMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
variable {n m q M : ℕ} {x y u v : Pt n}
namespace Smoothing

lemma Matches.same (q : ℕ) (x : Pt n) : Matches q x x := (matches_iff _ _ _).mpr rfl

lemma Matches.symm (h : Matches q x y) : Matches q y x :=
  (matches_iff _ _ _).mpr ((matches_iff _ _ _).mp h).symm

lemma Matches.trans (h : Matches q x y) (h' : Matches q y u) : Matches q x u :=
  (matches_iff _ _ _).mpr (((matches_iff _ _ _).mp h).trans ((matches_iff _ _ _).mp h'))

lemma Matches.iff (h : Matches q x y) (h' : Matches q u v) :
    Matches q x u ↔ Matches q y v :=
  ⟨fun H => (h.symm.trans H).trans h',fun H => (h.trans H).trans h'.symm⟩

lemma Matches.add (h : Matches q x y) (h' : Matches q u v) :
    Matches q (x+u) (y+v) := fun i => DQ.mod_add (h i) (h' i)

lemma Matches.sub (h : Matches q x y) (h' : Matches q u v) :
    Matches q (x-u) (y-v) := by
  intro i
  simp only [Pi.sub_apply,sub_sub_sub_comm (x i) (u i)]
  exact dvd_sub (h i) (h' i)

lemma Matches.cancel (h : Matches q (x+u) (y+u)) : Matches q x y := by
  intro i
  simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using h i

lemma Matches.zero_iff : Matches q x 0 ↔ ∀ i, (q:ℤ) ∣ x i := by
  simp only [Matches,Pi.zero_apply,sub_zero]

lemma Matches.mul {g : ℕ} (h : Matches q x y) : Matches (g*q) (DQ.times g x) (DQ.times g y) := by
  intro i
  rw [DQ.times,DQ.times,Nat.cast_mul,← mul_sub]
  exact mul_dvd_mul_left _ (h i)

end Smoothing

namespace DQ

lemma times_add (q : ℕ) (x y : Pt n) : times q (x+y) = times q x + times q y := by
  ext i
  simp [times,mul_add]

lemma times_linear (q : ℕ) (P : Fin m → Pt n) (x : Pt n) :
    linear P (times q x) = times q (linear P x) := by
  ext i
  simp only [linear,times,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma times_zero (q : ℕ) (x : Pt n) : Matches q (times q x) 0 :=
  Matches.zero_iff.mpr fun _ => dvd_mul_right _ _

lemma times_iff {g : ℕ} (hg : 0 < g) :
    Matches (g*q) (times g x) (times g y) ↔ Matches q x y := by
  apply forall_congr'
  intro i
  rw [times,times,Nat.cast_mul,← mul_sub]
  exact mul_dvd_mul_iff_left (by omega : (g:ℤ) ≠ 0)

lemma match_add_iff (x y z : Pt n) (q : ℕ) :
    Matches q (x+y) z ↔ Matches q y (z-x) := by
  apply forall_congr'
  intro i
  rw [Pi.add_apply,Pi.sub_apply,show x i + y i - z i = y i - (z i-x i) by ring]

lemma match_point (h : Matches q x y) : ∃ z, y + times q z = x := by
  choose z hz using h
  exact ⟨z,funext fun i => (sub_eq_iff_eq_add'.mp (hz i)).symm⟩

lemma linear_add (A : Fin m → Pt n) (x y : Pt n) :
    linear A (x+y) = linear A x + linear A y := by
  ext r
  simp [linear,mul_add,sum_add_distrib]

lemma linear_sub (A : Fin m → Pt n) (x y : Pt n) :
    linear A (x-y) = linear A x - linear A y := by
  ext r
  simp [linear,mul_sub,sum_sub_distrib]

end DQ
end FourTerm
