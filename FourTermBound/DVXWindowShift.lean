module

public import FourTermBound.DVXWindowContact

@[expose] public section

/-!
# The contact of a window with a whole-number shift of the stacked variable

Written by Claude (step C7 for `SampleContacts`, part a4 of the plan in the
work log). `window_contact` (DS section 4 at one sample) was stated with the
whole-number shift of `contact_shift` equal to zero. For the raw form of
statement 4 the left factor of the reassembled product has to be bounded,
and the constant of the stacked variable (`windowConst`) is not: its
whole-number parts have to be taken out, by a whole-number vector `p y` that
may depend on the point. `window_contact_shift` is `window_contact` with
such a shift: the left variable of the reassembled product is

  inverse S (agreeE y) + windowConst y + asReal (p y).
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

/-- `window_contact` with a whole-number shift `p` of the stacked variable
that may depend on the point. -/
theorem window_contact_shift (h₀ : gs.X 0 = 0) {r : ℝ} (hr : exp (-(12*Bd/2)) ≤ r)
    (hS : Signal.Selection.Basis (Signal.Selection.rowsAt
      (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).test
      (fun y => a₁ (Φ.eval y)) (windowVar σ V T₀)) S)
    (p : Pt N → Pt (d + k * (m' + 1)))
    {ok : (Pt N → Signal.Pair d k) → Prop}
    (ho : ∀ c : Vec (d + k * (m' + 1)), Bounded c 1 →
      ok ((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).reassemble
        (fun y => Signal.Selection.inverse S (agreeE σ V T₀ S ξ wf R y) +
          windowConst σ V T₀ y + asReal (p y))
        (fun y => Signal.Selection.inverse S (-agreeY Φ ξ y))
        (fun y => Signal.Selection.inverse S (agreeN σ V T₀ S ξ wf R y)) c)) :
    Signal.Contact b r F V.support (fun y => a₁ (Φ.eval y)) g.X g.Z ok :=
  contact_shift
    (W:=retune (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim) hr)
    (θ:=windowVar σ V T₀) (θ':=windowLin σ V T₀) (κ:=windowConst σ V T₀) (S:=S)
    (Y:=agreeY Φ ξ) (E:=agreeE σ V T₀ S ξ wf R) (N:=agreeN σ V T₀ S ξ wf R)
    (l:=fun y => Signal.Selection.inverse S (agreeE σ V T₀ S ξ wf R y) +
      windowConst σ V T₀ y + asReal (p y)) (p:=p)
    (fun _ hy => window_realize σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim
      h₀ hy)
    hS (fun y _ => windowVar_split σ V T₀ y) (window_agree σ V T₀ S ξ wf R)
    (fun _ _ => rfl) ho

end window

end DX
end FourTerm
