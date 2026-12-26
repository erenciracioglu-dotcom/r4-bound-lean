module

public import FourTermBound.DVGeometric

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate

namespace Pack
variable {α β : Type} {s : Finset α} {t : Finset β} {r : ℝ}

lemma select {f : α → ℝ} (hs : s.Nonempty) (h : r ≤ avg s f) : ∃ i ∈ s, r ≤ f i := by
  by_contra! k
  have h₀ := sum_lt_sum_of_nonempty hs (fun i hi => k i hi)
  rw [sum_const,nsmul_eq_mul,mul_comm] at h₀
  rw [avg,le_div_iff₀ (by exact_mod_cast card_pos.mpr hs)] at h
  exact h₀.not_ge h

lemma fraction {f : α → ℝ} (hs : s.Nonempty) (hf : ∀ i ∈ s, f i ≤ 1) (h : r ≤ avg s f)
    (hr : 0 ≤ r) :
    r/2 * s.card ≤ ((s.filter fun i => r/2 ≤ f i).card:ℝ) := by
  have hm (i : α) (hi : i ∈ s) : f i ≤ (if r/2 ≤ f i then (1:ℝ) else 0) + r/2 := by
    split
    · linarith only [hf i hi,hr]
    · linarith
  have e := sum_le_sum hm
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at e
  rw [avg,le_div_iff₀ (by exact_mod_cast card_pos.mpr hs)] at h
  linarith only [e,h]

def corr (t : Finset β) (v : β → α → ℂ) (i j : α) :=
  ‖cavg t fun x => v x i * conj (v x j)‖

theorem bessel (_hs : s.Nonempty) (ht : t.Nonempty)
    (v : β → α → ℂ) (g : β → ℂ) (hg : ∀ x ∈ t, ‖g x‖ ≤ 1) :
    ‖cavg s (fun i => cavg t (fun x => g x * v x i))‖^2 ≤
      avg s (fun i => avg s (fun j => corr t v i j)) := by
  rw [cavg.comm]
  simp_rw [cavg.mul]
  have h : ‖cavg t (fun x => g x * cavg s (v x))‖ ≤ avg t fun x => ‖cavg s (v x)‖ := by
    apply (cavg.norm_le_avg _ _).trans
    exact avg.mono fun x hx => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg _ hx)
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  apply (avg.sq_le t ht _).trans
  simp_rw [cavg.square s]
  rw [avg.swap]
  refine avg.mono fun i _ => avg.mono fun j _ => ?_
  rw [← cavg.re,corr]
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

theorem cluster {v : β → α → ℂ} {g : β → ℂ}
    (hs : s.Nonempty) (ht : t.Nonempty) (hg : ∀ x ∈ t, ‖g x‖ ≤ 1)
    (hv : ∀ x ∈ t, ∀ i ∈ s, ‖v x i‖ ≤ 1) (hr : 0 < r)
    (h : r ≤ ‖cavg s (fun i => cavg t (fun x => g x * v x i))‖) :
    ∃ i ∈ s, ∃ S ⊆ s, S.Nonempty ∧ r^2/2 * s.card ≤ (S.card:ℝ) ∧
      ∀ j ∈ S, r^2/2 ≤ corr t v i j := by
  obtain ⟨i,hi,ha⟩ := select hs ((pow_le_pow_left₀ hr.le h 2).trans (bessel hs ht v g hg))
  have h₁ (j : α) (hj : j ∈ s) : corr t v i j ≤ 1 := by
    apply cavg.norm_le ht
    intro x hx
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv x hx i hi)).trans (hv x hx j hj)
  have hf := fraction hs h₁ ha (sq_nonneg r)
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  exact ⟨i,hi,_,filter_subset _ _,card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
    ((by positivity : 0 < r^2/2*(s.card:ℝ)).trans_le hf)),hf,fun _ hj => (mem_filter.mp hj).2⟩

end Pack
end FourTerm
