module

public import FourTermBound.DVProgBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DX
open DG
variable {d : ℕ}

/-- Index of the cell of `t` in a cutting of the integers of `[-M, M]` into
at most five intervals, each with an odd number of points and at most
`2 * m + 1` of them. -/
def cut (M m : ℕ) (t : ℤ) : ℕ :=
  if t ≤ -(M:ℤ) + 2*m then 0
  else if t ≤ -(M:ℤ) + 2*m + 1 then 1
  else if t ≤ -(M:ℤ) + 4*m + 2 then 2
  else if t ≤ -(M:ℤ) + 4*m + 3 then 3
  else 4

lemma cut_lt (M m : ℕ) (t : ℤ) : cut M m t < 5 := by
  unfold cut
  split_ifs <;> omega

/-- Every cell of the cutting is empty or is a symmetric interval
`[u - k, u + k]` with `k ≤ m`. -/
lemma cut_cell {M m : ℕ} (hm : M ≤ 3*m+2) (hM : m ≤ M) (j : ℕ) :
    (∀ t : ℤ, |t| ≤ (M:ℤ) → cut M m t ≠ j) ∨
    ∃ (u : ℤ) (k : ℕ), k ≤ m ∧
      ∀ t : ℤ, (|t| ≤ (M:ℤ) ∧ cut M m t = j) ↔ |t - u| ≤ (k:ℤ) := by
  by_cases h0 : j = 0
  · subst h0
    right
    refine ⟨-(M:ℤ)+m,m,le_rfl,fun t => ?_⟩
    unfold cut
    rw [abs_le,abs_le]
    split_ifs <;> simp <;> omega
  by_cases h1 : j = 1
  · subst h1
    by_cases hc : m < M
    · right
      refine ⟨-(M:ℤ)+2*m+1,0,Nat.zero_le _,fun t => ?_⟩
      unfold cut
      rw [abs_le,abs_le]
      split_ifs <;> simp <;> omega
    · left
      intro t ht
      rw [abs_le] at ht
      unfold cut
      split_ifs <;> omega
  by_cases h2 : j = 2
  · subst h2
    by_cases hc : M ≤ m
    · left
      intro t ht
      rw [abs_le] at ht
      unfold cut
      split_ifs <;> omega
    by_cases hd : M ≤ 2*m
    · right
      refine ⟨(m:ℤ)+1,M-m-1,by omega,fun t => ?_⟩
      unfold cut
      rw [abs_le,abs_le]
      split_ifs <;> simp <;> omega
    · right
      refine ⟨-(M:ℤ)+3*m+2,m,le_rfl,fun t => ?_⟩
      unfold cut
      rw [abs_le,abs_le]
      split_ifs <;> simp <;> omega
  by_cases h3 : j = 3
  · subst h3
    by_cases hc : 2*m+2 ≤ M
    · right
      refine ⟨-(M:ℤ)+4*m+3,0,Nat.zero_le _,fun t => ?_⟩
      unfold cut
      rw [abs_le,abs_le]
      split_ifs <;> simp <;> omega
    · left
      intro t ht
      rw [abs_le] at ht
      unfold cut
      split_ifs <;> omega
  by_cases h4 : j = 4
  · subst h4
    by_cases hc : 2*m+2 ≤ M
    · right
      refine ⟨2*(m:ℤ)+2,M-2*m-2,by omega,fun t => ?_⟩
      unfold cut
      rw [abs_le,abs_le]
      split_ifs <;> simp <;> omega
    · left
      intro t ht
      rw [abs_le] at ht
      unfold cut
      split_ifs <;> omega
  left
  intro t _
  have := cut_lt M m t
  omega

lemma mem_one {M : Fin d → ℕ} {v : Pt d} :
    v ∈ Progression.box M 1 ↔ ∀ i, |v i| ≤ (M i:ℤ) := by
  rw [Progression.mem]
  refine forall_congr' fun i => ?_
  rw [one_mul]
  constructor <;> intro h <;> exact_mod_cast h

/-- The cell indices of a point of the box, coordinate by coordinate. -/
def cellCode (M : Fin d → ℕ) (v : Pt d) : Fin d → ℕ :=
  fun i => cut (M i) (M i/3) (v i)

/-- Pigeonhole over the cells of a box. A sum over the box `M` is at most
`5^d` times the norm of the sum over one translate `u + box k` with
`3 * k ≤ M` coordinate by coordinate, lying inside the box. -/
theorem cell_pigeon (G : Pt d → ℂ) (M : Fin d → ℕ) :
    ∃ (u : Pt d) (k : Fin d → ℕ), (∀ i, 3 * k i ≤ M i) ∧
      (∀ w ∈ Progression.box k 1, u + w ∈ Progression.box M 1) ∧
      ‖∑ v ∈ Progression.box M 1, G v‖ ≤
        5^d * ‖∑ w ∈ Progression.box k 1, G (u + w)‖ := by
  have hT : ∀ v ∈ Progression.box M 1,
      cellCode M v ∈ Fintype.piFinset (fun _ : Fin d => range 5) := fun v _ =>
    Fintype.mem_piFinset.mpr fun i => mem_range.mpr (cut_lt _ _ _)
  have hnat : (Fintype.piFinset (fun _ : Fin d => range 5)).card = 5^d := by
    rw [Fintype.card_piFinset]
    simp
  have hcard : (((Fintype.piFinset (fun _ : Fin d => range 5)).card:ℕ):ℝ) = 5^d := by
    rw [hnat]
    norm_num
  have hne : (Fintype.piFinset (fun _ : Fin d => range 5)).Nonempty :=
    ⟨fun _ => 0,Fintype.mem_piFinset.mpr fun _ => mem_range.mpr (by norm_num)⟩
  have hsum := sum_fiberwise_of_maps_to hT G
  have hle : ∑ _σ ∈ Fintype.piFinset (fun _ : Fin d => range 5),
        ‖∑ v ∈ Progression.box M 1, G v‖ ≤
      ∑ σ ∈ Fintype.piFinset (fun _ : Fin d => range 5),
        (5:ℝ)^d * ‖∑ v ∈ (Progression.box M 1).filter (fun v => cellCode M v = σ), G v‖ := by
    rw [sum_const,nsmul_eq_mul,← mul_sum,hcard]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← hsum]
    exact norm_sum_le _ _
  obtain ⟨σ,_,hσ⟩ := exists_le_of_sum_le hne hle
  have hm3 (i : Fin d) : M i ≤ 3*(M i/3)+2 := by omega
  have hm1 (i : Fin d) : M i/3 ≤ M i := Nat.div_le_self _ _
  by_cases he : ∀ i, ∃ t : ℤ, |t| ≤ (M i:ℤ) ∧ cut (M i) (M i/3) t = σ i
  · have hx (i : Fin d) := (cut_cell (hm3 i) (hm1 i) (σ i)).resolve_left (fun h => by
      obtain ⟨t,ht,e⟩ := he i
      exact h t ht e)
    choose u k hk huk using hx
    refine ⟨u,k,fun i => by have := hk i; omega,?_,?_⟩
    · intro w hw
      rw [mem_one] at hw ⊢
      intro i
      exact ((huk i (u i + w i)).mpr (by simpa using hw i)).1
    · have e : ∑ v ∈ (Progression.box M 1).filter (fun v => cellCode M v = σ), G v =
          ∑ w ∈ Progression.box k 1, G (u + w) := by
        apply sum_nbij' (fun v => v - u) (fun w => u + w)
        · intro v hv
          rw [mem_filter,mem_one] at hv
          rw [mem_one]
          intro i
          exact (huk i (v i)).mp ⟨hv.1 i,congrFun hv.2 i⟩
        · intro w hw
          rw [mem_one] at hw
          rw [mem_filter,mem_one]
          have h2 (i : Fin d) := (huk i (u i + w i)).mpr (by simpa using hw i)
          exact ⟨fun i => (h2 i).1,funext fun i => (h2 i).2⟩
        · intro v _
          exact add_sub_cancel u v
        · intro w _
          exact add_sub_cancel_left u w
        · intro v _
          rw [add_sub_cancel]
      rw [← e]
      exact hσ
  · push Not at he
    obtain ⟨i,hi⟩ := he
    have e : (Progression.box M 1).filter (fun v => cellCode M v = σ) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro v hv hc
      exact hi (v i) (mem_one.mp hv i) (congrFun hc i)
    rw [e,sum_empty,norm_zero,mul_zero] at hσ
    refine ⟨0,fun _ => 0,fun i => by simp,?_,hσ.trans (by positivity)⟩
    intro w hw
    rw [zero_add]
    rw [mem_one] at hw ⊢
    intro i
    exact (hw i).trans (by simp)

end DX
end FourTerm
