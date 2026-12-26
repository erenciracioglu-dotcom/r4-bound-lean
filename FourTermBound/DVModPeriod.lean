module

public import FourTermBound.DVPolarSpace

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid
variable {κ : Type} {n d q : ℕ}

def repeatRow (q : ℕ) (a : κ → ℤ) : κ → ℤ := fun s => (q:ℤ)*a s

lemma repeated {a : κ → ℤ} {b : ℝ} (hq : (q:ℝ) ≤ exp b) (ha : ∀ s, |(a s:ℝ)| ≤ 1)
    (s : κ) : |(repeatRow q a s:ℝ)| ≤ exp b := by
  rw [repeatRow,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (ha s)).trans hq

def PeriodicPanel (q : ℕ) (f : Panel n κ → ℂ) :=
  ∀ X V : Panel n κ, f (X + q • V) = f X

lemma repeat_step (i : Fin n) (a : κ → ℤ) (q y : ℕ) :
    stepRow i (repeatRow q a) y = q • stepRow i a y := by
  funext j t
  simp only [stepRow,repeatRow,Pi.smul_apply,nsmul_eq_mul,mul_ite,mul_zero]
  split <;> ring

lemma PeriodicPanel.split {F : Panel n κ → ℂ} (h : PeriodicPanel q F)
    (hf : ∀ X, ‖F X‖ ≤ 1) (a c : κ → ℤ) :
    SplitWeight (repeatRow q a) (repeatRow q c) F := by
  intro i j X
  refine ⟨fun _ => F X,fun _ => 1,fun _ => hf _,by simp,?_⟩
  intro y z
  simp only [repeat_step,mul_one]
  rw [h,h]

variable [Fintype κ]

lemma scale_row (R : κ → κ → Pt d) (a c : κ → ℤ) (z : Vec d) (q : ℕ) :
    rowValue (contract R (repeatRow q a) (repeatRow q c)) z =
      (q:ℝ)^2 * rowValue (contract R a c) z := by
  simp only [rowValue,contract,repeatRow,Int.cast_sum,Int.cast_mul,Int.cast_add,
    Int.cast_natCast,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma repeats_detect [DecidableEq κ] {W : Kernel d} {R : κ → κ → Pt d} (hq : 0 < q)
    {Z : Space W κ} (he : pair R Z.val ≠ 0) :
    ∃ s t : κ, ∃ z, W.mem z ∧
      rowValue (contract R (repeatRow q (unitAt s)) (repeatRow q (unitAt t))) z ≠ 0 := by
  have hh := pair_symm R (symmetric Z)
  by_contra! h
  have hy (s t : κ) : rowValue (R s t + R t s) (Z.val s t) = 0 := by
    have hd := h s t (Z.val s t) (inside Z _ _)
    rw [scale_row,unit_contract] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by positivity)
  simp only [hy,sum_const_zero] at hh
  apply he
  linarith only [hh]

end DM
end FourTerm
