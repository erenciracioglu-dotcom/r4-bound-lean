module

public import FourTermBound.DVCubeBasis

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
variable {j : ℕ} {u : Option (Fin j) → κ → ℤ} {o : κ} {p : Fin j → κ}
open Matrix
variable {b r t : ℝ}

def Cost {α : Type} (a : α → ℤ) (r : ℝ) := ∀ t, |(a t:ℝ)| ≤ exp r

variable {x y : κ → ℤ} {l : ℤ}

omit [Fintype κ] in
lemma Cost.relax (h : Cost x r) (h' : r ≤ t) : Cost x t :=
  fun i => (h i).trans (exp_monotone h')

omit [Fintype κ] in
lemma Cost.sub (h : Cost x r) (h' : Cost y r) : Cost (x-y) (r+1) := by
  intro i
  rw [Pi.sub_apply,Int.cast_sub,exp_add]
  apply (abs_sub _ _).trans
  nlinarith only [h i,h' i,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos r).le]

omit [Fintype κ] in
lemma Cost.scale (h : Cost x r) (hl : |(l:ℝ)| ≤ exp t) : Cost (l • x) (t+r) := by
  intro i
  simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Int.cast_mul,abs_mul,exp_add]
  exact mul_le_mul hl (h i) (abs_nonneg _) (exp_pos _).le

omit [Fintype κ] in
lemma Cost.sum {α : Type} [Fintype α] {f : α → κ → ℤ} (h : ∀ i, Cost (f i) r)
    (ha : (Fintype.card α:ℝ) ≤ exp t) : Cost (∑ i, f i) (t+r) := by
  intro i
  simp only [Finset.sum_apply,Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=univ) fun l _ => h l i).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,exp_add]
  exact mul_le_mul_of_nonneg_right ha (exp_pos _).le

lemma Cost.pair (h : Cost x r) (h' : Cost y t) (hc : (Fintype.card κ:ℝ) ≤ exp b) :
    |(coord y x:ℝ)| ≤ exp (b+(r+t)) := by
  change |(dotInt x y:ℝ)| ≤ _
  simp only [dotInt,Int.cast_sum,Int.cast_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=univ) fun i _ =>
    (abs_mul _ _).le.trans (mul_le_mul (h i) (h' i) (abs_nonneg _) (exp_pos _).le)).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,exp_add]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

variable [DecidableEq κ]
omit [Fintype κ] in
lemma Cost.unitAt (s : κ) : Cost (DM.unitAt s) 0 := by
  intro t
  rw [exp_zero]
  exact unit_bound _ _

omit [Fintype κ] in
lemma raw_size (hb : 100 ≤ b) (hj : (j:ℝ) ≤ b) (hu : ∀ i, Cost (u i) b)
    (p : Fin j → κ) (i : Fin j) : Cost (rawDual u p i) (b+2*b^2) := by
  have he (t : Fin j) : smallRow (pivot u p t) (exp b) := fun l => hu _ (p l)
  apply Cost.sum _ (by rw [Fintype.card_fin]; linarith only [hj,add_one_le_exp b])
  intro t
  simpa only [add_zero] using (Cost.unitAt (p t)).scale
    (DK.adj_cost (by linarith only [hb]) hj he t i)

lemma forms_size (hb : 100 ≤ b) (hj : (j:ℝ) ≤ b) (hc : (Fintype.card κ:ℝ) ≤ exp b)
    (hu : ∀ i, Cost (u i) b) (o : κ) (p : Fin j → κ) (i : Option (Fin j)) :
    Cost (forms o u p i) (4*b+2*b^2) := by
  cases i with
  | none =>
    have he (t : Fin j) : smallRow (pivot u p t) (exp b) := fun l => hu _ (p l)
    exact ((Cost.unitAt o).scale (DK.det_cost (by linarith only [hb]) hj he)).relax
      (by linarith only [hb])
  | some i =>
    have h := raw_size hb hj hu p i
    have h' := (Cost.unitAt o).scale (h.pair (hu none) hc)
    exact ((h.relax (by linarith only [hb])).sub h').relax (by linarith only [hb])

end Cube
end DM
end FourTerm
