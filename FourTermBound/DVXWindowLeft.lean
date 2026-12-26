module

public import FourTermBound.DVXLeftOrbit
public import FourTermBound.DVXWindowShift

@[expose] public section

/-!
# The left factor of the reassembled product of a window

Written by Claude (step C7 for `SampleContacts`, part a4 of the plan in the
work log). `windowShift` is the whole-number shift of the stacked variable
at a point of the block that takes the whole-number parts out of the
constant of the stacked variable (`constShift` at the frozen offsets of the
point). With this shift in `window_contact_shift`, the left piece of the
reassembled product is, at every point, the value of one orbit in the index
variables of the point (`window_left`): the orbit `leftOrbit` built from the
`Top` structure of the window, the pivot frame, the slow parts of the pivot
rows and the bounded vector `c`.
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

variable {n m m' d k N M : ℕ}

lemma errVec_append {J : Box} {Ls : ℝ} {g₀ : Fin M → Pt J.n → ℝ}
    (R : ∀ j, Phase.Parts J Ls (g₀ j)) (α : Fin M → ℝ) (β : Fin M → Fin m' → ℝ)
    (v : Pt J.n) (z : Pt m') :
    errVec R α β (Fin.append v z) =
      fun j => Phase.error R v j + fracPart (α j) (β j) z := by
  unfold errVec
  rw [keptPart_append,frozenPart_append]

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

/-- The whole-number shift of the stacked variable at a point of the block. -/
def windowShift (y : Pt N) : Pt (d + k * (m' + 1)) :=
  constShift F.G (topRounded (topShift T₀)) (topComposed (topShift T₀)) q
    ((topShift T₀).θ 0) (frozenOffset V σ y)

/-- The left piece of the reassembled product of a window, with the shift
`windowShift`, is the left orbit at the index variables of the point. -/
theorem window_left (c : Vec (d + k * (m' + 1))) (y : Pt N) :
    F.G.prod ((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).e y)
        (((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1
            hdim).direction y).J
          (Signal.Selection.inverse S (agreeE σ V T₀ S ξ wf R y) + windowConst σ V T₀ y +
            asReal (windowShift σ V D₀ a₁ T₀ y) + c)) =
      DH.pointAt
        (leftOrbit (J := (Groups.head (restrict V σ)).box) F.G
          (topRounded (topShift T₀)) (topComposed (topShift T₀)) (topShift T₀).e q K₀
          ((topShift T₀).θ 0) S R (fun j => cornerValue σ V Φ (ξ j))
          (fun j => frozenCoef σ Φ (ξ j)) c)
        (indexVar V σ y) := by
  rw [indexVar,leftOrbit_at (topShift T₀).iso (topRounded (topShift T₀))
    (topComposed (topShift T₀)) (topShift T₀).e q (topShift T₀).θ S R
    (fun j => cornerValue σ V Φ (ξ j)) (fun j => frozenCoef σ Φ (ξ j)) c
    (keptIndex V σ y) (frozenOffset V σ y),errVec_append]
  rfl

end window

end DX
end FourTerm
