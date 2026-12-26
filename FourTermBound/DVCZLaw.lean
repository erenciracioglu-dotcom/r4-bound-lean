module

public import FourTermBound.AEBase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
variable {G I : Type} [Fintype G] [Fintype I]

structure Law (G : Type) [Fintype G] where
  prob : G → ℝ
  nn : ∀ x, 0 ≤ prob x
  total : ∑ x, prob x = 1

namespace Law
variable {μ ν : Law G} {f g : G → ℝ} {v w : ℝ}

def mean (μ : Law G) (f : G → ℝ) := ∑ x, μ.prob x * f x

lemma mono (μ : Law G) (h : ∀ x, f x ≤ g x) : μ.mean f ≤ μ.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nn x)

lemma const (μ : Law G) (v : ℝ) : μ.mean (fun _ => v) = v := by
  rw [mean,← sum_mul,μ.total,one_mul]

lemma nonneg (μ : Law G) (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.mean f :=
  sum_nonneg fun x _ => mul_nonneg (μ.nn x) (h x)

lemma bound (μ : Law G) (h : ∀ x, f x ≤ v) : μ.mean f ≤ v :=
  (μ.mono h).trans_eq (μ.const _)

lemma add (μ : Law G) (f g : G → ℝ) :
    μ.mean (fun x => f x + g x) = μ.mean f + μ.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

lemma sub (μ : Law G) (f g : G → ℝ) :
    μ.mean (fun x => f x - g x) = μ.mean f - μ.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

lemma right (μ : Law G) (f : G → ℝ) (v : ℝ) :
    μ.mean (fun x => f x * v) = μ.mean f * v := by
  simp only [mean,← mul_assoc,← sum_mul]

lemma left (μ : Law G) (v : ℝ) (f : G → ℝ) :
    μ.mean (fun x => v * f x) = v * μ.mean f := by
  simp only [mean,mul_left_comm (μ.prob _) v,← mul_sum]

lemma swap (μ : Law G) (ν : Law I) (F : G → I → ℝ) :
    μ.mean (fun x => ν.mean (F x)) = ν.mean (fun y => μ.mean (fun x => F x y)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

omit [Fintype I] in
lemma swap_sum (μ : Law G) (s : Finset I) (F : G → I → ℝ) :
    μ.mean (fun x => ∑ y ∈ s, F x y) = ∑ y ∈ s, μ.mean (fun x => F x y) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

omit [Fintype I] in
lemma swap_avg (μ : Law G) (s : Finset I) (F : G → I → ℝ) :
    μ.mean (fun x => ShiftRoth.avg s (F x)) =
    ShiftRoth.avg s (fun y => μ.mean (fun x => F x y)) := by
  simp only [ShiftRoth.avg,div_eq_mul_inv,right,swap_sum]

end Law
end CZ
end FourTerm
