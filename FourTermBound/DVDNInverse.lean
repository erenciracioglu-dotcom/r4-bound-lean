module

public import FourTermBound.DVDNRepair

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

attribute [local irreducible] K E B P T
variable {p : ℕ} {I : Box}

variable {A : RealSquare n} {X Y : Draw n}

lemma expand (A : RealSquare n) (τ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    A.mulVec x i - τ/4 * x i = ∑ j, noise τ A i j * x j := by
  simp [Matrix.mulVec,dotProduct,noise,sub_mul,ite_mul,sum_sub_distrib]

lemma Narrow.lower (h : Narrow τ A) (ht : 0 < τ) (x : Fin n → ℝ) (i : Fin n)
    (hi : ∀ j, |x j| ≤ |x i|) :
    τ/8 * |x i| ≤ |A.mulVec x i| := by
  have hh : |A.mulVec x i - τ/4*x i| ≤ τ/500 * |x i| := by
    rw [expand]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.sum ht i) (abs_nonneg _))
    rw [sum_mul]
    exact sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi j) (abs_nonneg _)
  have ha := abs_sub (A.mulVec x i) (A.mulVec x i - τ/4*x i)
  rw [sub_sub_cancel,abs_mul,abs_of_pos (by positivity : 0 < τ/4)] at ha
  linarith only [ha,hh,mul_nonneg ht.le (abs_nonneg (x i))]

lemma Narrow.max_bound (h : Narrow τ A) (ht : 0 < τ)
    (x : Fin n → ℝ) {r : ℝ} (hx : ∀ j, |A.mulVec x j| ≤ r) (i : Fin n) :
    |x i| ≤ 8/τ*r := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun l => |x l|) ⟨i,mem_univ _⟩
  have he := (h.lower ht x j (fun l => hj l (mem_univ l))).trans (hx j)
  apply (hj _ (mem_univ _)).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  linarith only [he]

theorem Narrow.det (h : Narrow τ A) (ht : 0 < τ) : A.det ≠ 0 := by
  intro he
  obtain ⟨x,hx,hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  apply hx
  funext i
  have hu := h.max_bound ht x (r:=0) (by simp [hh]) i
  rwa [mul_zero,abs_nonpos_iff] at hu

lemma Narrow.pull (h : Narrow τ A) (ht : 0 < τ) (x : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (i : Fin n) : |(A⁻¹).mulVec x i| ≤ 8/τ := by
  have hs : A.mulVec ((A⁻¹).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.det ht)),
      Matrix.one_mulVec]
  simpa only [mul_one] using h.max_bound ht ((A⁻¹).mulVec x) (r:=1) (by rw [hs];exact hx) i

theorem Narrow.inverse (h : Narrow τ A) (ht : 0 < τ) (i : Fin n) :
    ∑ j, |A⁻¹ i j| ≤ 8/τ := by
  let x := fun j => if 0 ≤ A⁻¹ i j then (1:ℝ) else -1
  have hx (j) : |x j| ≤ 1 := by unfold x;split <;> norm_num
  have he : (A⁻¹).mulVec x i = ∑ j, |A⁻¹ i j| := by
    rw [Matrix.mulVec,dotProduct]
    apply sum_congr rfl
    intro j _
    unfold x
    split
    next h' => rw [mul_one,abs_of_nonneg h']
    next h' => rw [mul_neg_one,abs_of_neg (lt_of_not_ge h')]
  rw [← he]
  exact (le_abs_self _).trans (h.pull ht x hx i)

end DN
end FourTerm
