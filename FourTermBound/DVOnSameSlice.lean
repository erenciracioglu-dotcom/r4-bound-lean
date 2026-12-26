module

public import FourTermBound.DVAdjustScalar

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

variable {C D : ℕ} {z α β : ℝ} {A : Item}
open Cover


variable {g : Orbit I.n A.d A.k} {S : Progressions J.n} {w : Pt I.n → ℝ} {u : ℝ}

lemma Ranges.scalar (h : Ranges I J N U b) (hn : 0 < I.n)
    (hL : b^5000000 ≤ log N) (hS : Slice (b^200000) J S) :
    Settings I J N U S (scalarCost b) := by
  have hb := h.large
  have he := cost_grows hb
  have hp := h.toSides.nonzero
  have hl := large_log h
  refine ⟨h.dim,⟨hn,h.dim_bound.trans he⟩,h.sides,(scalar_threshold hb).trans hL,
    fun i => ?_,fun i => ?_,fun i => ?_,hS.subset,?_,fun j => ?_⟩
  · linarith only [h.old i,hl,hb]
  · apply le_trans _ (h.lower i)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_monotone (neg_le_neg he))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_exp (show 0 ≤ scalarCost b by linarith only [hb,he])))
    linarith only [h.upper i,Nat.cast_nonneg (α:=ℝ) (I.H i)]
  · apply hS.step.trans
    apply exp_monotone
    unfold scalarCost
    linarith only [grows hb,hb]
  apply le_trans _ (hS.length j)
  have ht : (N:ℝ) ≤ 2*J.H j := by exact_mod_cast h.half j
  apply (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (span_gap hb) (Nat.cast_nonneg _)

lemma Ranges.preserved (h : Ranges I J N U b)
    (he : exp (-(b^200000)) ≤ (rule I J.n U).prob
        (fun P => exp (-b)/4 ≤ carried A g S (weight I f c) P)) :
    exp (-scalarCost b) < (rule I J.n U).prob
      (fun P => exp (-scalarCost b) < carried A g S
        (against I f ((1+c)*baseline c (avg I.sites f))) P) := by
  have hh : exp (-scalarCost b) < exp (-(b^200000)) := by
    linarith only [span_gap h.large,exp_pos (-scalarCost b)]
  apply (hh.trans_le he).trans_le
  apply Rule.prob_mono
  intro P _ hP
  rw [doubled]
  linarith only [stronger h.large,hP]

end DI.Sample
end FourTerm
