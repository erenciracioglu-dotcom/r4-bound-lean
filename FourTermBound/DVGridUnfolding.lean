module

public import FourTermBound.DVMeshError

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL.Reindex
open Matrix MeasureTheory FiberSum FiberSum.Cover Grid Smoothing
open scoped ENNReal

variable {γ β : Type} {a q : ℕ} {ι : Type} (e : γ ⊕ β ≃ Fin a)

variable [Fintype γ] [Fintype β]

variable {D : β → ℝ} {M : Matrix γ γ ℝ} (X : (β → ℤ) → γ → ℝ)
  {F : Pt a → Vec a → ℝ≥0∞}

variable [DecidableEq γ]

variable {G : Pt a → (γ → ℝ) → ℝ} {R : Pt a → Vec a → ℝ}

variable {r L : ℝ}

/-- Integral through a continuous deck and a grid of large axes. The
offset of the continuous lattice is allowed to depend arbitrarily
on the integer vector of large-axis labels. -/
theorem unfolding (hm : M.det ≠ 0) (hd : ∀ i, 0 < D i)
    (hq : 0 < q) (ht : Test q a L R)
    (hg : ∀ u, Measurable (G u)) (he : Trace e D M X R G)
    (hk : ∀ u ∈ DQ.cube a q, Integrable (G u) (volume.restrict (cube γ)))
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : ∀ i, (q:ℝ) ≤ r * D i) :
    Expected (volume.restrict (cube γ)) (fun t => avg (DQ.cube a q) fun u => G u t)
      (avg (DQ.cube a q) fun u => ∫ z, shifted e D R u z) ∧
    |avg (DQ.cube a q) (fun u => ∫ z, shifted e D R u z) -
      avg (DQ.cube a q) (fun u => ∫ z, R u z)| ≤ L*r*4^a :=
  ⟨signed e X hm hd hq ht.period ht.meas hg he hk
    (Test.shifted_int e ht hd hr hr' hs),Test.error e ht hq hd hr hr' hs⟩

end DL.Reindex

end FourTerm
