module

public import FourTermBound.DVXTwistPieces
public import FourTermBound.DVXFreezePiece

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.LiftLaw Cubes Cubes.Count

variable {p d C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}

/-- DP section 3, the form used in DS section 2. A twist at budget `r` has a
modulus `q ≤ exp r` such that for every plan with this modulus and mesh `M`
on a slice, every sample with `PathData` and every `g` of modulus at most
one: if the slice mean of the twist along the path times `g` is larger than
the two losses, then on some piece of the plan the mean of `g` alone is at
least that mean less the two losses. -/
theorem twist_part {r : ℝ} {τ : Pt I.n → ℂ} (ht : Twist A r τ) (hr : 0 ≤ r)
    (hv : 0 < chartWidth (B p) w) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp r ∧ ∀ (M : ℕ) (V : Progressions A.box.n)
      (Q : Parts.Plan V q M) (a : ℝ), DI.Slice a A.box V →
      ∀ R : Drawn A, PathData A R →
      ∀ g : Pt A.box.n → ℂ, (∀ z ∈ V.support, ‖g z‖ ≤ 1) →
      (A.total:ℝ)/M + exp r * (16 * A.total / M) <
        ‖cavg V.support (fun z => τ (R.R.site z) * g z)‖ →
      ∃ x ∈ Q.starts, ‖cavg V.support (fun z => τ (R.R.site z) * g z)‖ -
        (A.total:ℝ)/M - exp r * (16 * A.total / M) ≤
          ‖cavg (Q.piece x).support g‖ := by
  obtain ⟨q,hq0,hq1,hL⟩ := twist_pieces ht hr hv
  refine ⟨q,hq0,hq1,?_⟩
  intro M V Q a hs R hR g hg hpos
  have hε : (0:ℝ) ≤ exp r * (16 * A.total / M) := by positivity
  exact freeze_piece (τ := fun z => τ (R.R.site z)) Q hε
    (fun z hz => ht.1 _ (R.R.into (hs.subset hz))) hg
    (fun x hx z hz z' hz' => hL M V Q a hs R hR x hx z hz z' hz') hpos

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- The same for the actual sampling rule of the atlas. -/
theorem twist_part_atlas {r : ℝ} {τ : Pt I.n → ℂ}
    (ht : Twist ((S.actualDensities call).atlas y) r τ) (hr : 0 ≤ r) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp r ∧
      ∀ (M : ℕ) (V : Progressions ((S.actualDensities call).atlas y).box.n)
      (Q : Parts.Plan V q M) (a : ℝ),
      DI.Slice a ((S.actualDensities call).atlas y).box V →
      ∀ R ∈ (S.draw call y).nodes,
      ∀ g : Pt ((S.actualDensities call).atlas y).box.n → ℂ,
      (∀ z ∈ V.support, ‖g z‖ ≤ 1) →
      (((S.actualDensities call).atlas y).total:ℝ)/M +
          exp r * (16 * ((S.actualDensities call).atlas y).total / M) <
        ‖cavg V.support (fun z => τ (R.R.site z) * g z)‖ →
      ∃ x ∈ Q.starts, ‖cavg V.support (fun z => τ (R.R.site z) * g z)‖ -
        (((S.actualDensities call).atlas y).total:ℝ)/M -
          exp r * (16 * ((S.actualDensities call).atlas y).total / M) ≤
          ‖cavg (Q.piece x).support g‖ := by
  obtain ⟨q,hq0,hq1,hL⟩ := twist_part ht hr (mul_pos (exp_pos _) call.width)
  exact ⟨q,hq0,hq1,fun M V Q a hs R hR =>
    hL M V Q a hs R (path_data_atlas S call y hR)⟩

end atlas

end DX
end FourTerm
