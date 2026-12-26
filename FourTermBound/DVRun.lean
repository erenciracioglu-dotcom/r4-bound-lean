module

public import FourTermBound.DVState
public import FourTermBound.DVInterval

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


variable {p N : ℕ} {c : ℝ} {S : Finset ℕ}

lemma initial_track (c : ℝ) (h : 0 < N) (hsize : (p:ℝ)^J ≤ log N)
    (hs : S ⊆ Icc 1 N) (hf : APFree 4 S) (hg : (N:ℝ) * exp (-(p:ℝ)/4) < S.card) :
    ∃ s : State, Track p c 0 s := by
  let s : State := ⟨interval N h,onInterval S,0,Fin.elim0,1/100,exp (-(p:ℝ)/4)⟩
  refine ⟨s, ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact ⟨Nat.zero_lt_one,interval_sparse h hf,by norm_num [s],le_rfl,exp_pos _,
      interval_score h hs hg⟩
  · change 1 ≤ 1 + 0 * _
    simp
  · change 0 ≤ _
    exact Nat.zero_le _
  · change -log (1/100) ≤ _
    simp only [one_div,log_inv,neg_neg,Nat.cast_zero,zero_mul,add_zero,le_refl]
  · change _ ≤ log (exp (-(p:ℝ)/4))
    simp only [log_exp,Nat.cast_zero,zero_mul,add_zero,le_refl]
  · change _ ≤ (interval N h).volume
    rwa [Box.volume,interval_card h,Nat.cast_zero,zero_mul,sub_zero]

lemma last_track (hr : Ready p c) (ha : Improvement p c) (start : ∃ s, Track p c 0 s) :
    ∃ s, Track p c (p^2) s := by
  have run (i : ℕ) (hi : i ≤ p^2) : ∃ s, Track p c i s := by
    induction i with
    | zero => exact start
    | succ i ih =>
      obtain ⟨s,hs⟩ := ih (by omega)
      obtain ⟨t,ht⟩ := ha s hs.toValid (hs.room hr (by omega))
      exact ⟨t,hs.next hr hi ht⟩
  exact run _ le_rfl

theorem finite_bound (hr : Ready p c) (ha : Improvement p c)
    (h : 0 < N) (hsize : (p:ℝ)^J ≤ log N) (hs : S ⊆ Icc 1 N) (hf : APFree 4 S) :
    (S.card : ℝ) ≤ (N:ℝ)*exp (-(p:ℝ)/4) := by
  by_contra! hg
  obtain ⟨s,hs⟩ := last_track hr ha (initial_track c h hsize hs hf hg)
  have lo : 0 ≤ log s.g := by
    linarith only [hs.g,hr.enough,Nat.cast_nonneg (α:=ℝ) p]
  exact (log_neg hs.target hs.below).not_ge lo

lemma attain (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ APFree 4 S ∧ S.card = r 4 N := by
  let F := (Icc 1 N).powerset.filter (fun S => APFree 4 S)
  have hn : F.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    exact fun a d _ ht => (notMem_empty _ (ht 0 (by decide)))
  obtain ⟨S,hm,he⟩ := Finset.exists_mem_eq_sup F hn (fun S => S.card)
  obtain ⟨hs,hf⟩ := mem_filter.mp hm
  exact ⟨S, mem_powerset.mp hs,hf,he.symm⟩

end FourTerm
