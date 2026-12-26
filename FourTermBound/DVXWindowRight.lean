module

public import FourTermBound.DVXRightFactor
public import FourTermBound.DVXWindowContact

@[expose] public section

/-!
# The right factor of the reassembled product of a window

Written by Claude (step C7 for `SampleContacts`, part a3 of the plan in the
work log). `window_contact` (DS section 4 at one sample) ends in the
reassembled product of the window coordinates. Its right-hand end is the
inserted map of the point at the pivot inverse of the rational parts
`agreeN`, times the right factor of the coordinates. `window_right` writes
this end, at every point `y` of the support, as one rational point with
denominator

  step ^ 2 * (2 * (denominator of the pivots * common denominator * q))

and numerators that are Astra's lines and quadrics with integer
coefficients at the coordinates of `y`, for any numbering `τ` of the
coordinates. This is `stack_right_actual` for the window: the three
ingredients are the ones of the window by definition.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.Groups DI.Sample

variable {n m m' d k N : ℕ}

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}

section window
variable (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) {g : Orbit N d k}
  {Φ : AffSite n N} {b : ℝ} (D₀ : DJ.Expansion F (b^2)) (a₁ : Pt n → ℝ)
  (T₀ : DH.Top F (Signal.hidden D₀ V.support (fun y => a₁ (Φ.eval y)) g.X g.Z)
    (Groups.head (restrict V σ)).box L gs K₀ q
    (keepPath (Φ.perm σ) (Groups.head (restrict V σ)) (Groups.tail (restrict V σ)).base)
    (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ))
      (Groups.tail (restrict V σ)).base))
  {Bd Lz : ℝ} (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
  (hz : 1 + ∑ t : Fin m', (V.step:ℝ) * V.len (σ (Fin.natAdd m t)) ≤ exp Lz)
  (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
  (hdim : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd)
  (S : DK.Frame (d + k * (m' + 1)))
  (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ) (wf : Fin (d + k * (m' + 1)) → Pt m')
  {Ls : ℝ}
  (R : ∀ j, Phase.Parts (Groups.head (restrict V σ)).box Ls (rowEquation σ V T₀ S ξ wf j))

/-- The right-hand end of the reassembled product of a window, in the
coordinates of the point. -/
theorem window_right {ι : Type} [Fintype ι] (τ : ι ≃ Fin N) :
    ∃ (X : Fin d → DQ.Line ι) (Y : Fin k → DQ.Quadric ι), ∀ y ∈ V.support,
      F.G.prod
          (((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1
              hdim).direction y).J
            (Signal.Selection.inverse S (agreeN σ V T₀ S ξ wf R y)))
          ((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).right y) =
        DQ.pair (V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)))
          (fun i => (X i).eval (fun r => y (τ r)))
          (fun j => (Y j).eval (fun r => y (τ r))) := by
  obtain ⟨C₀⟩ := Phase.action (stackInsertion (0 : Pt m') q (topShift T₀).iso)
    (stack_integral hk 0 (topShift T₀).iso)
  obtain ⟨X,Y,h⟩ := stack_right_actual (J := (Groups.head (restrict V σ)).box) τ V σ hk
    (topShift T₀).iso C₀ (topShift T₀).positive (topShift T₀).rat S R
    (fun j => cornerValue σ V Φ (ξ j)) (fun j => frozenCoef σ Φ (ξ j))
  exact ⟨X,Y,fun y hy => h y hy⟩

end window

end DX
end FourTerm
