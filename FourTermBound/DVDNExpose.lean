module

public import FourTermBound.DVDNBaseLaw
public import FourTermBound.DVRedraw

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

open DT

variable {A : Chart p w U}

lemma count_event {α : Type} (s : Finset α) (R : α → Prop) :
    avg s (fun x => if R x then 1 else 0) = ((s.filter R).card:ℝ)/s.card := by
  rw [avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma single_value {α : Type} (s : Finset α) (R : α → Prop)
    (h : ∀ x y, R x → R y → x = y) :
    avg s (fun x => if R x then 1 else 0) ≤ 1/(s.card:ℝ) := by
  rw [count_event]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_one.mpr fun x hx y hy => h x y (mem_filter.mp hx).2 (mem_filter.mp hy).2

namespace Chart
variable (A : Chart p w U)

def replace (u : Inputs A) (i : Fin I.n) (j : Option (Fin A.total)) (z : ℤ) : Inputs A :=
  (avg.reset u.1 i j z,u.2)

theorem expose (call : Call p C δ w t I f U) (i : Fin I.n) (j : Option (Fin A.total))
    (g : Inputs A → ℝ) :
    (A.prior call).apply g = (A.prior call).apply fun u =>
      avg (A.choices true i j) fun z => g (A.replace u i j z) := by
  rw [A.prior_apply call,A.prior_apply call,avg.commute,avg.commute (A.seeds true) (A.seeds false)]
  apply avg.congr
  intro y _
  exact (avg.refresh_entry (A.choices true) (A.seeds_pos call true) i j (fun x => g (x,y))).symm

theorem rare (call : Call p C δ w t I f U) (i : Fin I.n) (j : Option (Fin A.total))
    (R : Inputs A → Prop) (h : ∀ u x y, R (A.replace u i j x) → R (A.replace u i j y) → x = y) :
    (A.prior call).prob R ≤ exp (-(P p^12)) := by
  rw [Rule.prob,A.expose call i j]
  apply (A.prior call).cap (exp_pos _).le
  intro u _
  apply (single_value _ (fun x => R (A.replace u i j x)) (h u)).trans
  rw [one_div,exp_neg]
  exact inv_anti₀ (exp_pos _) (A.count_big call true i j)

end Chart
end DN
end FourTerm
