module

public import FourTermBound.DVXWindowAgree
public import FourTermBound.DVXContactShift

@[expose] public section

/-!
# The contact of a window, from its pivot rows and their partners

Written by Claude (step C6 for `SampleContacts`; DS section 4, formula (8)
and the substitution after it). For a window whose hidden space is the one
of Astra's `Signal.Contact`, a frame of pivot rows of the important rows,
and partner frequencies whose slopes are split (`window_agree`), the shifted
pivot theorem `contact_shift` gives Astra's `Signal.Contact` for any output
property `ok` that holds for the reassembled product

  [left factor . inserted (slow part + frozen constant + c)]
    . [fixed pattern at the site . inserted (minus the partners at the site)]
    . [inserted (rational part) . rational right factor].

The accuracy parameter of Astra's coordinates is free above a floor
(`retune`), so the contact is obtained at any `r` above that floor.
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

/-- The same coordinates with another accuracy parameter above the floor. -/
def retune {β : Type} {s : Finset β} {F : Test d k} {H : AddSubgroup (Vec k)}
    {b Bd r : ℝ} {mm : ℕ} (W : Signal.Coordinates F H s b Bd r mm) {r' : ℝ}
    (h : exp (-(12*Bd/2)) ≤ r') : Signal.Coordinates F H s b Bd r' mm :=
  { W with floor := h }

lemma asReal_zero {D : ℕ} : asReal (0 : Pt D) = 0 := by
  funext i
  simp [asReal]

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
  (P : ∀ j, Phase.Parts (Groups.head (restrict V σ)).box Ls (rowEquation σ V T₀ S ξ wf j))

/-- DS section 4 at one sample, in Astra's form: the contact of the window
from the reassembled product. -/
theorem window_contact (h₀ : gs.X 0 = 0) {r : ℝ} (hr : exp (-(12*Bd/2)) ≤ r)
    (hS : Signal.Selection.Basis (Signal.Selection.rowsAt
      (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).test
      (fun y => a₁ (Φ.eval y)) (windowVar σ V T₀)) S)
    {ok : (Pt N → Signal.Pair d k) → Prop}
    (ho : ∀ c : Vec (d + k * (m' + 1)), Bounded c 1 →
      ok ((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).reassemble
        (fun y => Signal.Selection.inverse S (agreeE σ V T₀ S ξ wf P y) +
          windowConst σ V T₀ y)
        (fun y => Signal.Selection.inverse S (-agreeY Φ ξ y))
        (fun y => Signal.Selection.inverse S (agreeN σ V T₀ S ξ wf P y)) c)) :
    Signal.Contact b r F V.support (fun y => a₁ (Φ.eval y)) g.X g.Z ok :=
  contact_shift
    (W:=retune (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim) hr)
    (θ:=windowVar σ V T₀) (θ':=windowLin σ V T₀) (κ:=windowConst σ V T₀) (S:=S)
    (Y:=agreeY Φ ξ) (E:=agreeE σ V T₀ S ξ wf P) (N:=agreeN σ V T₀ S ξ wf P)
    (l:=fun y => Signal.Selection.inverse S (agreeE σ V T₀ S ξ wf P y) +
      windowConst σ V T₀ y) (p:=fun _ => 0)
    (fun y hy => window_realize σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim
      h₀ hy)
    hS (fun y _ => windowVar_split σ V T₀ y) (window_agree σ V T₀ S ξ wf P)
    (fun y _ => by rw [asReal_zero,add_zero]) ho

end window

end DX
end FourTerm
