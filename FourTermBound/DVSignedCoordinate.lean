module

public import FourTermBound.DVDNChart
public import FourTermBound.DVDNFamily

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

variable (call : Call p C δ w t I f U)

def coordinate (v : ℝ) (r : Pt d) (s : ℝ) (x : Vec d) := -(v * rowValue r x)/s

structure ProjectionRow (U : Fiber I d) (r : Pt d) (s v b : ℝ) : Prop where
  zero : ∀ z, U.W.mem z → rowValue r z = 0
  size : (∑ i, |(r i:ℝ)|) * v ≤ s * exp (b^6)

namespace ProjectionRow
variable {r : Pt d} {s v : ℝ} (h : ProjectionRow U r s v b)

include h

lemma lip (hv : 0 < v) (hs : 0 < s) {K : ℝ} (hK : exp (b^6) ≤ K) :
    Lip (coordinate v r s) K := by
  intro x y a ha hm
  have he : |rowValue r x-rowValue r y| ≤ (∑ i, |(r i:ℝ)|)*a := by
    rw [rowValue,rowValue,← sum_sub_distrib,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (hm i) (abs_nonneg _)
  rw [coordinate,coordinate,← sub_div,neg_sub_neg,abs_div,abs_of_pos hs,abs_sub_comm,
    ← mul_sub,abs_mul,abs_of_pos hv,div_le_iff₀ hs]
  apply (mul_le_mul_of_nonneg_left he hv.le).trans
  rw [← mul_assoc,mul_comm v,mul_comm _ s,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.size.trans (mul_le_mul_of_nonneg_left hK hs.le)) ha

include call

lemma exact_at (hv : 0 < v) (y : Center U) (x : Pt I.n) :
    coordinate v r s (arg (value (chartPolys U (idCut I) y.val) x) v) =
      ((∑ i, r i * nearest ((U.C i).eval x-y.val i):ℤ):ℝ)/s := by
  have ht := h.zero _ (call.ranked.inside x)
  have hc := h.zero _ y.property
  simp only [rowValue] at ht hc
  simp only [coordinate,rowValue,arg,value,chartPolys,Quad.minus_eval,Quad.pull_eval,
    idCut_at,residual,← mul_div_assoc,← Finset.sum_div,mul_div_cancel₀ _ hv.ne',
    Int.cast_sum,Int.cast_mul,mul_sub,sum_sub_distrib,ht,hc]
  ring

lemma coordinates (hv : 0 < v) {H : Fin a → Pt d} {S : Vec a} (j : Fin a)
    (hr : H j = r) (hs : S j = s) (y : Center U) (x : Pt I.n) :
    coordinate v (H j) (S j) (arg (value (chartPolys U (idCut I) y.val) x) v) =
      Smoothing.linear H (integers (value (chartPolys U (idCut I) y.val) x)) j / S j := by
  rw [hr,hs,h.exact_at call hv y x]
  simp only [Smoothing.linear,integers,value,chartPolys,Quad.minus_eval,Quad.pull_eval,idCut_at,hr]

end ProjectionRow
end DN
end FourTerm
