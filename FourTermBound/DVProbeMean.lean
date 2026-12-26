module

public import FourTermBound.DVExpected
public import FourTermBound.DVForecastClose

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


variable {α : Type} [MeasurableSpace α] {ν : Measure α}

def mix (M : Modular O) (ν : Measure α) (G : α → Probe M) : Probe M := fun i u v r =>
  ∫ z, G z i u v r ∂ν

def Regular (M : Modular O) (ν : Measure α) (G : α → Probe M) :=
  ∀ i ∈ I.sites, ∀ u ∈ S.J.support, ∀ v ∈ S.V.support, ∀ r ∈ M.D.inputs.support,
    Integrable (fun z => G z i u v r) ν

theorem forecast_integral (M : Modular O) (ν : Measure α) (f : Pt I.n → ℝ)
    (G : α → Probe M) (hG : Regular M ν G) :
    Expected ν (fun z => forecast M f (G z)) (forecast M f (mix M ν G)) := by
  unfold forecast mean
  apply Expected.mean I.sites
  intro i hi
  apply Expected.mean S.J.support
  intro u hu
  apply Expected.mean S.V.support
  intro v hv
  unfold observe DQ.System.filterMean
  apply Expected.mul
  apply Expected.mul
  apply Expected.mean M.D.inputs.support
  intro r hr
  apply Expected.branch
  exact Expected.start (hG i hi u hu v hv r hr)

lemma choose_label (M : Modular O) (hf : ∀ i ∈ I.sites, |f i| ≤ 1)
    (Y : Label O) (hy : threshold (B p) S.μ / 6 ≤ Y.value M f) : BeforeMod M f := by
  let Q : Rule Unit := ⟨{()},fun _ => 1,fun _ _ => zero_le_one,by simp⟩
  refine ⟨hf,Unit,Q,fun _ => Y,?_⟩
  simpa [Q,Rule.apply] using hy

theorem integrated_to_mod [IsProbabilityMeasure ν] (ha : DQ.Suitable M.D (B p) (rank p))
    (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) (hf : ∀ i ∈ I.sites, |f i| ≤ 1)
    {G : Probe M} (hg : threshold (B p) S.μ / 5 ≤ forecast M f G)
    (Y : α → Label O) (hr : Regular M ν (fun z => (Y z).fiber M))
    {E : Pt I.n → ℝ} (he : ∀ i ∈ I.sites, 0 ≤ E i)
    (hc : Close M G (mix M ν (fun z => (Y z).fiber M)) E)
    (hb : avg I.sites E ≤ S.μ * exp (-(B p^18))) : BeforeMod M f := by
  have ht := forecast_close ha hx hd hf he hc hb
  have h := forecast_integral M ν f _ hr
  obtain ⟨z,hz⟩ := h.select (a:=threshold (B p) S.μ / 6)
    (by linarith only [hg,(abs_le.mp ht).2,threshold_pos S])
  rw [Label.forecast_eq] at hz
  exact choose_label M hf (Y z) hz.le

end DT
end FourTerm
