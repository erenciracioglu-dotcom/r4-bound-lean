module

public import FourTermBound.DVCMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
variable {α : Type} {s : Finset α} {c : α → ℂ} {b r : ℝ}

def above (s : Finset α) (c : α → ℂ) (r : ℝ) := s.filter fun i => exp (-r) ≤ ‖c i‖

def Few (s : Finset α) (c : α → ℂ) (b : ℝ) : Prop :=
  ∀ r : ℝ, b ≤ r → ((above s c r).card:ℝ) ≤ exp (r/2)

def below (s : Finset α) (c : α → ℂ) (r : ℝ) := s.filter fun i => ‖c i‖ < exp (-r)

lemma band (hr : 100 ≤ r) : exp ((r+1)/2)*exp (-r) + exp (-((r+1)/3)) ≤ exp (-(r/3)) := by
  rw [← exp_add]
  have h : exp (1/3) ≥ 4/3 := by linarith only [add_one_le_exp (1/3)]
  have h₁ : 4*exp ((r+1)/2+-r) ≤ exp (-(r/3)) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show 4 ≤ exp 3 by linarith only [add_one_le_exp 3]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith
  have h₂ : 4/3*exp (-((r+1)/3)) ≤ exp (-(r/3)) := by
    apply le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith
  linarith only [h₁,h₂]

lemma Few.tail_steps (h : Few s c b) (n : ℕ) (hb : b ≤ r) (hr : 100 ≤ r) :
    (∑ i ∈ below s c r, ‖c i‖) ≤ exp (-(r/3)) + s.card*exp (-(r+n)) := by
  induction n generalizing r with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    apply le_add_of_nonneg_of_le (exp_pos _).le
    apply le_trans (sum_le_sum (s:=below s c r)
      (fun i hi => (mem_filter.mp hi).2.le))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (exp_pos _).le
  | succ n ih =>
    let p := fun i => exp (-(r+1)) ≤ ‖c i‖
    have he : ((below s c r).filter (fun i => ¬ p i)) = below s c (r+1) := by
      ext i
      simp only [p,below,mem_filter,not_le]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (exp_strictMono
        (by linarith))⟩,h.2⟩⟩
    have h₁ : (∑ i ∈ (below s c r).filter p, ‖c i‖) ≤ exp ((r+1)/2)*exp (-r) := by
      apply le_trans (sum_le_sum (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2.le))
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply le_trans _ (h (r+1) (by linarith))
      exact Nat.cast_le.mpr (card_le_card fun i hi =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
    rw [← sum_filter_add_sum_filter_not _ p,he,Nat.cast_succ,
      show r+((n:ℝ)+1) = r+1+n by ring]
    linarith only [h₁,ih (r:=r+1) (by linarith) (by linarith),band hr]

theorem Few.tail (h : Few s c b) (hb : b ≤ r) (hr : 100 ≤ r) :
    (∑ i ∈ below s c r, ‖c i‖) ≤ exp (-(r/3)) := by
  by_contra! he
  let δ := (∑ i ∈ below s c r, ‖c i‖) - exp (-(r/3))
  have hd : 0 < δ := sub_pos.mpr he
  obtain ⟨n,hn⟩ := exists_nat_gt (s.card/δ)
  have hl : (s.card:ℝ) * exp (-(r+n)) < δ := by
    rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),mul_comm,← div_lt_iff₀ hd]
    linarith only [hr,hn,add_one_le_exp (r+n)]
  unfold δ at hl
  linarith only [hl,h.tail_steps n hb hr]

end DJ
end FourTerm
