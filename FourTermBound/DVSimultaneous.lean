module

public import FourTermBound.DVRestoreSlice
public import FourTermBound.DVEvents

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
open Grid DI
variable {I : Box} {b t δ : ℝ} {V : Progressions I.n}


variable {α β : Type} {s u : Finset α} {M ε r : ℝ} {g : α → ℂ}

lemma enlarge {c : ℝ} (hv : Slice b I V) (h : b ≤ c) : Slice c I V := by
  refine ⟨hv.subset,hv.step.trans (exp_monotone h),fun i => ?_⟩
  exact (mul_le_mul_of_nonneg_left (exp_monotone (neg_le_neg h)) (Nat.cast_nonneg _)).trans
    (hv.length i)

variable {Q : Rule α} {G : α → β → Pt I.n → ℂ}
variable {T : β → Prop}

def Controls {I : Box} (Q : Rule α) (T : β → Prop) (G : α → β → Pt I.n → ℂ)
    (W : Progressions I.n) (u : α → ℝ) : Prop :=
  ∀ i ∈ Q.nodes, 0 ≤ u i ∧ ∀ j, T j → ‖cavg W.support (G i j)‖ ≤ u i

/-- A single dominating function for all eligible slices and all
test parameters. Tests need only be defined on the common box. -/
theorem simultaneous (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) (hm : 0 ≤ M) (hr : 0 ≤ r)
    (hc : ∀ i ∈ Q.nodes, ∀ j, T j → ∀ z ∈ I.sites, ‖G i j z‖ ≤ M)
    (h : ∀ W, Slice b I W → ∃ u, Controls (I:=I) Q T G W u ∧ Q.apply u ≤ r) :
    ∃ u, Q.apply u ≤ exp ((6+18*I.n)*b)*r + exp (-(b/100))*M ∧
      ∀ V, Slice (b/100) I V → Controls (I:=I) Q T G V u := by
  have hh : ∀ W, ∃ u, W ∈ net b I → Controls (I:=I) Q T G W u ∧ Q.apply u ≤ r := by
    intro W
    by_cases hw : W ∈ net b I
    · obtain ⟨u,hu⟩ := h W (net_all hw)
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun ha => (hw ha).elim⟩
  choose u hu using hh
  refine ⟨fun i => (∑ W ∈ net b I, u W i) + exp (-(b/100))*M,?_,?_⟩
  · rw [Rule.add,Rule.apply_sum]
    refine add_le_add ?_ (Q.cap (by positivity) (fun _ _ => le_rfl))
    apply (sum_le_sum (fun W hw => (hu W hw).2)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (net_count hb) hr
  intro V hv i hi
  have hp (W) (hw : W ∈ net b I) : 0 ≤ u W i := ((hu W hw).1 i hi).1
  refine ⟨add_nonneg (sum_nonneg hp) (by positivity),?_⟩
  intro j hj
  obtain ⟨W,hw,hv',hs⟩ := net_covers hb hn hv
  apply (restore V.present W.present hv' hm (exp_pos _).le hs
    (fun z hz => hc i hi j hj z (hv.subset hz))).trans
  exact add_le_add_left ((((hu W hw).1 i hi).2 j hj).trans (single_le_sum hp hw)) _

end DP
end FourTerm
