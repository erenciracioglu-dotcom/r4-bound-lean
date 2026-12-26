module

public import FourTermBound.DVRealSection

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}


namespace RealSection
variable (R : RealSection O) (M : Modular O)
    (A : Fin k → Vec O.a) (D : Vec O.a → ℝ)

/-- Pointwise comparison in DT (4) for the external arguments actually
used by the forecast. The same error function works across these arguments. -/
def Compares : Prop :=
  ∀ i ∈ I.sites, S.active i → O.omitted i → R.walls.valid (normalized I i) →
    ∀ u ∈ S.J.support, ∀ v ∈ S.V.support, ∀ r ∈ M.D.inputs.support,
      |R.raw M i u v r - mix M R.law (R.adjusted M A) i u v r| ≤ D (O.real i)

/-- The chart-weighted estimate at the end of DT §3. -/
def SiteBound (O : Outputs S) (D : Vec O.a → ℝ) :=
  avg I.sites (fun i => cutoff (S.localArg i)*D (O.real i)) ≤ S.μ*exp (-(B p^80)/4)

lemma regular_label (hr : Regular M R.law (R.adjusted M A))
    (hx : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p) :
    Regular M R.law (fun z => (R.label hx hn A z).fiber M) := by
  intro i hi u hu v hv r h
  simp only [factor]
  exact (hr i hi u hu v hv r h).const_mul _

lemma close_label (hnn : ∀ y, 0 ≤ D y) (hc : R.Compares M A D)
    (hx : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p) :
    Close M (R.original M) (mix M R.law (fun z => (R.label hx hn A z).fiber M))
      (wallError S R.walls (fun i => D (O.real i))) := by
  intro i hi ha ho u hu v hv r h
  simp only [original,mix,factor,integral_const_mul]
  apply R.walls.close_at hx hn ha (hnn (O.real i)) R.det_cap
  exact fun hy => ⟨R.raw_cap M i u v r,hc i hi ha ho hy u hu v hv r h⟩

theorem reduce (ha : DQ.Suitable M.D (B p) (rank p)) (hx : 100 ≤ B p)
    (hn : (I.n:ℝ) ≤ B p) (hd : (d:ℝ) ≤ B p) (hf : ∀ i ∈ I.sites, |f i| ≤ 1)
    (hg : threshold (B p) S.μ / 5 ≤ forecast M f (R.original M))
    (hs : Strips S) (hr : Regular M R.law (R.adjusted M A))
    (hnn : ∀ y, 0 ≤ D y) (hc : R.Compares M A D) (hb : SiteBound O D) : BeforeMod M f := by
  let _ := R.prob
  exact integrated_to_mod ha hx hd hf hg (R.label hx hn A) (R.regular_label M A hr hx hn)
    (fun i _ => wallError_nonneg R.walls (fun i => hnn (O.real i)) i)
    (R.close_label M A D hnn hc hx hn) (wallError_avg R.walls hx hn hs hb)

end RealSection
end DT
end FourTerm
