module

public import FourTermBound.DVBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Series

variable {α : Type} {s : Finset α} {c : α → ℝ} {K h : ℝ}

def SparseLevels (s : Finset α) (c : α → ℝ) (K : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → ((s.filter fun i => exp (-t) ≤ c i).card:ℝ) ≤ exp (K+t/4)

lemma SparseLevels.reduce (a : SparseLevels s c K)
    {u : Finset α} (hu : u ⊆ s) (hh : 0 ≤ h) (he : ∀ i ∈ u, c i ≤ exp (-h)) :
    (∑ i ∈ u.filter (fun i => exp (-(h+1)) ≤ c i), c i) ≤ exp (K+1-h/2) := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card
    (filter_subset_filter (fun i => exp (-(h+1)) ≤ c i) hu))
  apply (sum_le_sum fun i hi => he i (mem_filter.mp hi).1).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (hc.trans (a _ (by linarith))) (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_monotone (by linarith)

lemma SparseLevels.step (a : SparseLevels s c K) (n : ℕ)
    {u : Finset α} (hu : u ⊆ s) (hh : 0 ≤ h) (he : ∀ i ∈ u, c i ≤ exp (-h))
    (hb : ∀ i ∈ u, c i = 0 ∨ exp (-(h+n)) < c i) :
    (∑ i ∈ u, c i) ≤ 3*exp (K+1-h/2) := by
  induction n generalizing h u with
  | zero =>
    have hz (i) (hi : i ∈ u) : c i = 0 := (hb i hi).resolve_right (by
      simpa using (he i hi).not_gt)
    rw [sum_eq_zero hz]
    positivity
  | succ n ih =>
    let p := fun i => exp (-(h+1)) ≤ c i
    have hi := ih (h:=h+1) ((filter_subset (fun i => ¬ p i) u).trans hu) (by linarith)
      (fun i hi => le_of_not_ge (mem_filter.mp hi).2) (fun i hi => by
        rw [show h+1+(n:ℝ) = h+↑(n+1:ℕ) by push_cast; ring]
        exact hb i (mem_filter.mp hi).1)
    have hd : 3*exp (K+1-(h+1)/2) ≤ 2*exp (K+1-h/2) := by
      rw [show K+1-(h+1)/2 = K+1-h/2-1/2 by ring,exp_sub,← mul_div_assoc,
        div_le_iff₀ (exp_pos _),mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith [add_one_le_exp (1/2:ℝ)]
    rw [← sum_filter_add_sum_filter_not u p]
    apply (add_le_add (a.reduce hu hh he) (hi.trans hd)).trans
    linarith

theorem SparseLevels.mass (a : SparseLevels s c K)
    {u : Finset α} (hu : u ⊆ s) (hh : 0 ≤ h) (he : ∀ i ∈ u, c i ≤ exp (-h))
    (hc : ∀ i ∈ u, 0 ≤ c i) :
    (∑ i ∈ u, c i) ≤ 3*exp (K+1-h/2) := by
  let n (i : α) := ⌊-log (c i)⌋₊ + 1
  apply a.step (u.sup n) hu hh he
  intro i hi
  rcases (hc i hi).eq_or_lt with hz|hp
  · exact Or.inl hz.symm
  right
  apply (lt_log_iff_exp_lt hp).mp
  have ht : (n i:ℝ) ≤ ((u.sup n:ℕ):ℝ) := by exact_mod_cast (Finset.le_sup (f:=n) hi)
  unfold n at ht
  push_cast at ht
  linarith only [hh,ht,Nat.lt_floor_add_one (-log (c i))]

end Cubes.Series
end FourTerm
