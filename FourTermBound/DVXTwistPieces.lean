module

public import FourTermBound.DVXPathAtlas
public import FourTermBound.DVPieceDistance
public import FourTermBound.DVPieceFits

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

/-- DP section 3 on the pieces of a plan. A twist at budget `r` has a modulus
`q ≤ exp r` such that for every plan with this modulus and mesh `M` on a
slice, along the path of any sample with `PathData`, the twist moves by at
most `exp r * (16 * total / M)` inside each piece. -/
theorem twist_pieces {r : ℝ} {τ : Pt I.n → ℂ} (ht : Twist A r τ) (hr : 0 ≤ r)
    (hv : 0 < chartWidth (B p) w) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp r ∧ ∀ (M : ℕ) (V : Progressions A.box.n)
      (Q : Parts.Plan V q M) (a : ℝ), DI.Slice a A.box V →
      ∀ R : Drawn A, PathData A R → ∀ x ∈ Q.starts,
      ∀ z ∈ (Q.piece x).support, ∀ z' ∈ (Q.piece x).support,
      ‖τ (R.R.site z) - τ (R.R.site z')‖ ≤ exp r * (16 * A.total / M) := by
  obtain ⟨q,hq0,hq1,hL⟩ := twist_freeze ht hr hv
  refine ⟨q,hq0,hq1,?_⟩
  intro M V Q a hs R hR x hx z hz z' hz'
  have hη : (0:ℝ) ≤ 2 / M := by positivity
  have hsub := Q.inside hx
  have hbz : z ∈ A.box.sites := hs.subset (hsub hz)
  have hbz' : z' ∈ A.box.sites := hs.subset (hsub hz')
  have hd (j : Fin A.box.n) := Q.distance (x:=x) hs
    (((Q.piece x).mem_support z).mp hz j) (((Q.piece x).mem_support z').mp hz' j)
  have h := hL (2/M) hη R hR z hbz z' hbz' (fun j => (hd j).1) (fun j => by
    have h2 : |(z j:ℝ) - z' j| ≤ 2 * (A.sides j:ℝ) / M := (hd j).2.1
    have e : (2:ℝ) / M * (A.sides j:ℝ) = 2 * (A.sides j:ℝ) / M := by ring
    rw [e]
    exact h2)
  have e2 : (8:ℝ) * A.total * (2 / M) = 16 * A.total / M := by ring
  rw [← e2]
  exact h

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- The same for the actual sampling rule of the atlas: every sample has
`PathData`. -/
theorem twist_pieces_atlas {r : ℝ} {τ : Pt I.n → ℂ}
    (ht : Twist ((S.actualDensities call).atlas y) r τ) (hr : 0 ≤ r) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp r ∧
      ∀ (M : ℕ) (V : Progressions ((S.actualDensities call).atlas y).box.n)
      (Q : Parts.Plan V q M) (a : ℝ),
      DI.Slice a ((S.actualDensities call).atlas y).box V →
      ∀ R ∈ (S.draw call y).nodes, ∀ x ∈ Q.starts,
      ∀ z ∈ (Q.piece x).support, ∀ z' ∈ (Q.piece x).support,
      ‖τ (R.R.site z) - τ (R.R.site z')‖ ≤
        exp r * (16 * ((S.actualDensities call).atlas y).total / M) := by
  obtain ⟨q,hq0,hq1,hL⟩ := twist_pieces ht hr (mul_pos (exp_pos _) call.width)
  exact ⟨q,hq0,hq1,fun M V Q a hs R hR =>
    hL M V Q a hs R (path_data_atlas S call y hR)⟩

end atlas

end DX
end FourTerm
