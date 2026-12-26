module

public import FourTermBound.DVIntervalMotion

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
variable {κ : Type} [Fintype κ] [DecidableEq κ] {I : Box} {b : ℝ}
  {S : Fin I.n → κ → Finset ℤ}

abbrev Panel (n : ℕ) (κ : Type) := Fin n → κ → ℤ

structure Rows (I : Box) (S : Fin I.n → κ → Finset ℤ) (b : ℝ) : Prop where
  dim : (Fintype.card κ:ℝ) ≤ exp b
  intervals : ∀ i j, ∃ l u, S i j = Icc l u
  widths : ∀ i j, (I.H i:ℝ)*exp (-b) ≤ (S i j).card

def stepRow {n : ℕ} (i : Fin n) (v : κ → ℤ) (y : ℕ) : Panel n κ :=
  fun h j => if h = i then (y:ℤ)*v j else 0

namespace Rows

lemma present (h : Rows I S b) : (avg.rectangle S).Nonempty := by
  apply Fintype.piFinset_nonempty.mpr
  intro i
  apply Fintype.piFinset_nonempty.mpr
  intro j
  have hi : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  exact card_pos.mp (Nat.cast_pos.mp ((mul_pos hi (exp_pos _)).trans_le (h.widths i j)))

lemma leave (h : Rows I S b) (i : Fin I.n) (j : κ) {v : ℤ} {y : ℕ}
    (hy : (y:ℝ)*exp (b^2) ≤ I.H i) (hv : |(v:ℝ)| ≤ exp b) :
    avg (avg.rectangle S) (fun X => if X i j + (y:ℤ)*v ∉ S i j then 1 else 0) ≤
      exp (2*b-b^2) := by
  rw [← avg.refresh_entry S h.present i j]
  apply avg.bound h.present
  intro X _
  simp only [avg.reset, Function.update_self]
  rw [avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hi : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  have hc : (((S i j).filter fun z => z + (y:ℤ)*v ∉ S i j).card:ℝ) ≤ y * exp b := by
    obtain ⟨l,u,e⟩ := h.intervals i j
    rw [e]
    apply (Nat.cast_le.mpr (ends l u (y*v))).trans
    rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) y)]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  rw [div_le_iff₀ ((mul_pos hi (exp_pos _)).trans_le (h.widths i j))]
  apply hc.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.widths i j) (exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (exp_pos (-b)).le)
    (exp_pos _).le)
  rw [mul_assoc (y:ℝ),mul_left_comm _ (y:ℝ),← exp_add,← exp_add]
  exact le_of_eq (by ring_nf)

lemma displace (h : Rows I S b) (hb : 100 ≤ b) (i : Fin I.n) (v : κ → ℤ)
    {y : ℕ} (hy : (y:ℝ)*exp (b^2) ≤ I.H i) (hv : ∀ j, |(v j:ℝ)| ≤ exp b)
    (f : Panel I.n κ → ℂ) (hf : ∀ X, ‖f X‖ ≤ 1) :
    ‖cavg (avg.rectangle S) (fun X => f (X + stepRow i v y)) - cavg (avg.rectangle S) f‖ ≤
      exp (-b)/4 := by
  apply (motion _ f hf _ (fun _ _ e => add_right_cancel e)).trans
  let g (j : κ) (X : Panel I.n κ) : ℝ := if X i j + (y:ℤ)*v j ∉ S i j then 1 else 0
  have he : avg (avg.rectangle S) (fun X => if X + stepRow i v y ∉ avg.rectangle S then 1 else 0)
      ≤ ∑ j, avg (avg.rectangle S) (g j) := by
    rw [avg.commute_sum]
    apply avg.mono
    intro X hX
    have hn (j : κ) (_ : j ∈ univ) : 0 ≤ g j X := by unfold g; split <;> norm_num
    split
    next e =>
      have hex : ∃ j, X i j + (y:ℤ)*v j ∉ S i j := by
        by_contra! he'
        apply e
        refine avg.mem_rectangle.mpr fun i' j => ?_
        by_cases hh : i' = i
        · subst i'
          simpa only [Pi.add_apply,stepRow,ite_true] using he' j
        simpa only [Pi.add_apply,stepRow,ite_eq_right hh,add_zero] using
          (avg.mem_rectangle.mp hX i' j)
      obtain ⟨j,hj⟩ := hex
      apply le_trans _ (single_le_sum hn (mem_univ j))
      exact (ite_eq_left hj).symm.le
    exact sum_nonneg hn
  apply (mul_le_mul_of_nonneg_left (he.trans (sum_le_sum fun j _ => h.leave i j hy (hv j)))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.dim (exp_pos _).le)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [le_div_iff₀ (by norm_num),← exp_add,mul_right_comm]
  apply (mul_le_mul_of_nonneg_right (show 2*4 ≤ exp b by linarith only [hb,add_one_le_exp b])
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  nlinarith only [hb]

end Rows
end DM
end FourTerm
