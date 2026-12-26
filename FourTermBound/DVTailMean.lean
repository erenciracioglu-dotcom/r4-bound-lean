module

public import FourTermBound.DVSiteDensity
public import FourTermBound.DVModelPrice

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

namespace LiftLaw
open DP
variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {V : Progressions A.total} {Atom Good : (Pt I.n → ℝ) → Prop}
  {a₀ : Pt I.n → ℝ} (D : Model I.sites (level b) (rate b) Atom Good a₀)

lemma total_slice (I : Box) (hb : 0 ≤ b) : DI.Slice b I (spatialBox I) := by
  refine ⟨(spatial_set I).subset,?_,fun i => ?_⟩
  · simpa [spatialBox] using one_le_exp hb
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hb))

include call in
lemma tiny_tol (hE : b^10000 ≤ E p) : 2*tol p ≤ exp (-(b^10000)) := by
  have hh : E p ≤ P p :=
    (le_self_pow₀ (by linarith only [dm_long call.forecast.large]) (by decide : (2:ℕ) ≠ 0)).trans
      call.late.size.1
  apply le_trans _ ((tol_cost call).trans (exp_monotone (neg_le_neg
    ((hE.trans hh).trans (le_self_pow₀ (by linarith only [call.high_P]) (by decide))))))
  linarith only [show 0 ≤ tol p from (exp_pos _).le]

def discardedMean (A : Chart p w U) (R : Pt I.n → ℝ) (Q : Drawn A) :=
  exp (A.total*b) * avg A.box.sites (fun z => |R (Q.R.site z)|)

theorem tail_mean (hb : B p ≤ b) (hE : b^10000 ≤ E p)
    (hs : H.Single call b) (hf : ∀ x ∈ I.sites, |a₀ x| ≤ 1) :
    (H.law call).apply (discardedMean (b:=b) A D.R) ≤ exp (-(b^4)) := by
  have hl := A.big.trans hb
  have hu : (A.total:ℝ) ≤ b := (A.parameters.dim call).trans hb
  have hh := hs _ (total_slice A.box (by linarith only [hl])) D.R (exp (b^9001))
    (exp_pos _) (D.tail_range hl hf)
  rw [spatial_set] at hh
  unfold discardedMean
  rw [Rule.mul]
  apply le_trans _ (tail_bill hl hu (tiny_tol call hE))
  exact mul_le_mul_of_nonneg_left
    (hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left D.tail_error (exp_pos _).le) _))
    (exp_pos _).le

theorem tail_slice (hv : DI.Slice b A.box V) (R : Pt I.n → ℝ) (Q : Drawn A) :
    avg V.support (fun z => |R (Q.R.site z)|) ≤ discardedMean (b:=b) A R Q :=
  magnify hv fun _ _ => abs_nonneg _

end LiftLaw
end DN
end FourTerm
