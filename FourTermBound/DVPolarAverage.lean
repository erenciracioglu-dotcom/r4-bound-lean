module

public import FourTermBound.DVAxesFixed
public import FourTermBound.DVPolarIntegral
public import FourTermBound.DVWholeAverage

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open DM DM.Cube Grid Cubes Cubes.Count Matrix FiberSum.Cover
variable {γ : Type} {d n j : ℕ} {W : Kernel d}


namespace RealAxes
variable (S : RealAxes W γ)

open MeasureTheory FiberSum.Split
open scoped ENNReal

variable [Fintype γ] [DecidableEq γ]
  {σ : Type} {D : ℕ} {b : ℝ} {c : Vec d}
  {M : Matrix γ γ ℝ} {f : γ → (Mono n → ℝ) → ℝ} {g : γ → (Pos j → ℝ) → ℝ}
  {X : σ → Mono n × γ → ℝ} {wt : σ → ℝ≥0∞} {Y : Table n j}
  {F : Space W (Var n) → ℝ}

omit [DecidableEq γ] in
lemma fixes_ae {ν : Measure (Mono n × γ → ℝ)}
    (hν : ∀ᵐ q ∂ν, ∀ i, (real (quadratics Y)).mulVec (Block.take q i) = 0) :
    ∀ᵐ Z ∂ν.map S.polarize, Fixed Z (hom (rows Y)) := by
  apply ae_all_iff.mpr
  intro s
  have hc := DM.read_cont (W:=W) (vertex (hom (rows Y)) s)
  rw [ae_map_iff S.polarize_cont.aemeasurable (isClosed_eq hc continuous_const).measurableSet]
  exact hν.mono fun _ hq => S.fixed hq s

def meanAt (c : Vec d) (M : Matrix γ γ ℝ) (Y : Table n j)
    (g : γ → (Pos j → ℝ) → ℝ) (X : σ → Mono n × γ → ℝ) (wt : σ → ℝ≥0∞)
    (Z : Space W (Var n)) :=
  (Whole.outer (quadratics Y) M g X wt (S.coordsAt c Z)).toReal

theorem fiberMean (hp : Profile F D b)
    (h : Whole.Averaged σ (quadratics Y) M f g)
    (he : ∀ Z, ENNReal.ofReal (F Z) = Whole.total M f X wt (S.coordsAt c Z)) :
    FiberMean (hom (rows Y)) F (S.meanAt c M Y g X wt) := by
  obtain ⟨ν,hν,ha,hb⟩ := h
  have hm := (S.polarize_cont (n:=n)).measurable
  have hq := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hν
  refine ⟨ν.map S.polarize,hq,S.fixes_ae ha,?_⟩
  intro Z
  apply hp.mean_of_lintegral
  have hc : Measurable (fun U => ENNReal.ofReal (F (Z+U))) :=
    (ENNReal.continuous_ofReal.comp (hp.cont.comp (continuous_const.add continuous_id))).measurable
  rw [lintegral_map hc hm]
  simp_rw [he,S.translated]
  exact hb X wt _

end RealAxes
end DL
end FourTerm
