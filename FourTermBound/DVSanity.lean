module

public import FourTermBound.WBase
public import FourTermBound.DVTail
public import FourTermBound.DVDK

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


/- Definitional equalities checked against the pre-existing arithmetic definitions. -/
theorem same_APFree : APFree = Erdos142.APFree := rfl
theorem same_r : r = Erdos142.r := rfl

theorem tiny_check : r 4 3 = 3 ∧ r 4 4 = 3 := by
  rw [same_r]
  have h : Erdos142.r 4 3 = 3 := Erdos142.r_eq_self_of_lt (by decide)
  exact ⟨h, le_antisymm (Erdos142.r_le_sub_div 4 4)
    (h.ge.trans (Erdos142.r_mono_right 4 (by decide : 3 ≤ 4)))⟩

def small (g : ℝ) : State :=
  ⟨interval 3 (by decide), onInterval (Icc 1 3), 0, Fin.elim0, 1/100, g⟩

theorem small_score (g w v : ℝ) (hg : g < 1) :
    Score (small g).I (small g).f (small g).C w v g := by
  apply interval_score _ Subset.rfl
  norm_num [Nat.card_Icc]
  linarith

theorem small_valid (p : ℕ) : Valid p (small (1/2)) := by
  refine ⟨by decide,interval_sparse _ ?_,by norm_num [small],le_rfl,
    by norm_num [small],small_score _ _ _ (by norm_num)⟩
  rw [same_APFree]
  exact Erdos142.apFree_Icc_of_lt (by decide)

/-- Checks the score and the conclusion on a three-point full interval.
The large-volume premise of Improvement is not asserted for this example. -/
theorem small_advance (p : ℕ) :
    Advance p (1/4) (small (1/2)) (small (growth (1/4) (1/2) 0 p)) := by
  have h : growth (1/4) (1/2) 0 p < 1 := by norm_num [growth]
  refine ⟨0,0,0,idCut _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    rfl, Nat.zero_lt_one, by simp [small], ?_, rfl, ?_, le_rfl, ?_, small_score _ _ _ h⟩
  · simp [small,Function.comp_def]
  · exact mul_le_of_le_one_right (by norm_num [small])
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold widthCost B; positivity)))
  · exact sub_le_self _ (by unfold loss K E B; have : 0 ≤ P p := log_natCast_nonneg _; positivity)

end FourTerm
