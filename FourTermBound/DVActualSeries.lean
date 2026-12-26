module

public import FourTermBound.DVSheetGroup
public import FourTermBound.DVSeriesModulus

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

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

namespace LiftLaw
variable (call : Call p C δ w t I f U)

lemma scales (V : Progressions A.total) (m : Assign A j q) (b : ℝ) :
    ∀ i, 0 ≤ (factors A V m b).scale i := by
  rintro (i|i)
  · exact sq_nonneg (A.large.N i)
  exact sq_nonneg (A.small.N i)

include call in
/-- DO §4 on all actual axes, with the two groups of axes separated
as in DT. The same expansion works throughout the output box.
Each term has one common modulus over every output and coefficient. -/
theorem actual_series (hj : j ≤ 3) (hv : DI.Slice b A.box V)
    (hb : B p ≤ b) (m : Assign A j q) :
    let P := factors A V m b
    ((P.indices (b^30)).card:ℝ) ≤ exp (b^33) ∧
    (∑ x ∈ P.indices (b^30), ‖P.weight x‖) ≤ exp (b^22) ∧
    (∀ x ∈ P.indices (b^30), ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤ exp (b^33) ∧
      P.Motion x Q (exp (b^33))) ∧
    ∀ z, P.Range (b^6) z → ‖outputAvg A V m z‖ ≤ exp (b^22) ∧
      ‖outputAvg A V m z - P.series (b^30) z‖ ≤ exp (-(b^29)) := by
  have h := factor_price call hj hv hb m
  refine ⟨h.size,h.mass,fun _ hx => h.common (scales V m b) hx,?_⟩
  intro z hz
  rw [factor_avg m z b]
  exact ⟨h.norm_bound hz,h.error hz⟩

end LiftLaw
end DN

end FourTerm
