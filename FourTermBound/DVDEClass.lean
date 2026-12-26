module

public import FourTermBound.DVDEExact

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}


theorem Setting.full_box (h : Setting I b) (hd : 0 < D)
    (hc : (D:ℝ) ≤ exp (b^34)) (p : Pt I.n) :
    ∃ V : Progressions I.n, V.step = D ∧ V.support = fiber I D p ∧ LongPart I V := by
  obtain ⟨V,hv,ha⟩ := h.child (D:=D) (q:=1) (by simpa using hd)
    (by simpa using hc) (Matches.same D p)
  have he : V.step = D := by simpa only [mul_one] using hv.step
  refine ⟨exactBox I V,he,by rw [hv.exact ha,he],?_⟩
  intro i
  exact (hv.lower i).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (exactBox.ge I V i)) (by positivity))

lemma Setting.full_slice (h : Setting I b) (hd : 0 < D)
    (hc : (D:ℝ) ≤ exp (b^34)) (p : Pt I.n) :
    ∃ V : Progressions I.n, DI.Slice (2*b^34) I V ∧ V.step = D ∧ V.support = fiber I D p := by
  obtain ⟨V,he,hv,hl⟩ := h.full_box hd hc p
  have hb := h.base
  refine ⟨V,⟨?_,?_,?_⟩,he,hv⟩
  · rw [hv]
    exact filter_subset _ _
  · rw [he]
    apply hc.trans
    exact exp_monotone (by linarith only [basic hb (by decide : 0 < 34),hb])
  intro i
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (V.len i:ℝ)]
  apply (hl i).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [he,show 2*b^34 = b^34+b^34 by ring,exp_add]
  exact mul_le_mul (by linarith only [hb,basic hb (by decide : 0 < 34),add_one_le_exp (b^34)])
    hc (Nat.cast_nonneg _) (exp_pos _).le

end Branch

end DE
end FourTerm
