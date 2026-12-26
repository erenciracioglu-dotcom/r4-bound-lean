module

public import FourTermBound.DVTrapOverlap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
namespace LinearMesh
open Cubes.Hat MeasureTheory Smoothing
variable {D a x y K : ℝ} {p : ℤ → ℝ} {s : Finset ℤ}

variable {t : Finset ℤ} {u v : ℤ}

namespace Trap

lemma fixed (F : ℤ → ℝ) (S t : Finset ℤ) (i : ℤ) (h : ∀ j ∈ t, i+j ∈ S) :
    ∑ n ∈ S, (if n-i ∈ t then F n else 0) = ∑ j ∈ t, F (i+j) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun j _ => i+j) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨h j hj,by simpa using hj⟩
  · intro x _ y _ he
    exact add_left_cancel he
  · intro n hn
    exact ⟨n-i,(mem_filter.mp hn).2,add_sub_cancel _ _⟩
  · intros
    rfl

lemma full_avg {S : Finset ℤ} (h : ∀ i ∈ s, ∀ j ∈ t, i+j ∈ S) (F : ℤ → ℝ) :
    avg s (fun i => avg t (fun j => F (i+j))) = ∑ n ∈ S, law s t n * F n := by
  have hh (n : ℤ) : ((overlap s t n).card:ℝ)*F n =
      ∑ i ∈ s, if n-i ∈ t then F n else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  have he (n : ℤ) : law s t n * F n =
      (∑ i ∈ s, if n-i ∈ t then F n else 0) / (s.card*t.card:ℝ) := by
    rw [law,div_mul_eq_mul_div,hh]
  simp only [he,avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm (s:=S)]
  have ht : ∑ i ∈ s, ∑ n ∈ S, (if n-i ∈ t then F n else 0) = ∑ i ∈ s, ∑ j ∈ t, F (i+j) :=
    sum_congr rfl fun i hi => fixed _ _ _ _ (h i hi)
  rw [ht,mul_inv_rev,← mul_assoc]


theorem apply_law (hd : 1 ≤ D) (h : ∀ x ∈ s, ∀ y ∈ t, |((x+y:ℤ):ℝ)| ≤ 2*D)
    (F : ℤ → ℝ) :
    avg s (fun i => avg t (fun j => F (i+j))) =
      ∑ n ∈ interval (3*D), law s t n * F n :=
  full_avg (fun i hi j hj => (int_mem _).mpr ((h i hi j hj).trans (by linarith only [hd]))) _

theorem sample (hd : 1 ≤ D) (ha : 0 ≤ a) (hs : D ≤ exp a*s.card)
    (ht : D ≤ exp a*(Icc u v).card)
    (h : ∀ x ∈ s, ∀ y ∈ Icc u v, |((x+y:ℤ):ℝ)| ≤ 2*D) :
    Sample D (2*a) (law s (Icc u v)) := by
  have hp := zero_lt_one.trans_le hd
  have hs' := pos_of_mul_pos_right (hp.trans_le hs) (exp_pos _).le
  have ht' := pos_of_mul_pos_right (hp.trans_le ht) (exp_pos _).le
  refine ⟨hd,nn_law _ _,off h,fun n => (bound hp hs' ht n).trans
    (exp_monotone (by linarith only [ha])),step hp hs ht,?_⟩
  have he := apply_law hd h (fun _ => 1)
  simp only [mul_one,avg.const (card_pos.mp (Nat.cast_pos.mp ht')),
    avg.const (card_pos.mp (Nat.cast_pos.mp hs'))] at he
  exact he.symm

end Trap
end LinearMesh
end FiberSum
end FourTerm
