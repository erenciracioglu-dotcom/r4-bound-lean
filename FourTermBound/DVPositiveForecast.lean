module

public import FourTermBound.DVDLReach

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



lemma RealSection.original_nonneg (R : RealSection O) (M : Modular O)
    (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) (r : Pt M.D.m) :
    0 ≤ R.original M i u v r := by
  rw [original]
  apply mul_nonneg R.det_cap.1
  split
  · exact integral_nonneg fun _ => (S.F.cap _ _).1
  exact le_rfl

lemma RealSection.nonpos (R : RealSection O) (M : Modular O)
    (hf : ∀ i ∈ I.sites, f i ≤ 0) :
    forecast M f (R.original M) ≤ 0 := by
  apply avg.bound I.present
  intro i hi
  apply avg.bound S.J.present
  intro u _
  apply avg.bound S.V.present
  intro v _
  rw [observe,Setup.costAt]
  apply mul_nonpos_of_nonpos_of_nonneg
  · apply mul_nonpos_of_nonpos_of_nonneg _ (S.weight_nonneg _ _ _)
    rw [Outputs.site]
    split
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (factor_pos (fun j => (O.small j).1)).le (cutoff_cap _).1) (hf _ hi)
    exact le_rfl
  rw [DQ.System.filterMean]
  apply mul_nonneg (by positivity)
  apply avg.nonneg
  intro r _
  split
  · exact R.original_nonneg _ _ _ _ _
  exact le_rfl

lemma signed_from_forecast (call : Call p C δ w t I f U) {c : ℝ} (hc : 0 < c)
    {R : RealSection O} (hs : 0 < forecast M (fun i => f i-(1+c)*t) (R.original M)) :
    ∀ i ∈ I.sites, |f i-(1+c)*t| ≤ 1 := by
  have ht : (1+c)*t < 1 := by
    by_contra! h
    exact hs.not_ge (R.nonpos M (fun i hi => sub_nonpos.mpr
      ((call.sparse.bounds i hi).2.trans h)))
  have hp : 0 < (1+c)*t := mul_pos (by positivity) call.target
  intro i hi
  rw [abs_le]
  constructor <;> linarith only [ht,hp,(call.sparse.bounds i hi).1,(call.sparse.bounds i hi).2]

end DT
end FourTerm
