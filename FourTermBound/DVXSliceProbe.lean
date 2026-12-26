module

public import FourTermBound.DVXSliceReading
public import FourTermBound.DVModeLocate
public import FourTermBound.DVModeProbe

@[expose] public section

/-!
# An important row of a window against one site function of the menu

Written by Claude (step C6 for `SampleContacts`; DS section 4, "Form a
fixed menu of site functions ... first split v ... to freeze e_0 at the mesh
precision"). Astra's `mode_locate` is stated for any progression, so it
applies to the exterior pair of `window_slice_reading`: for an important row
`u` of a window there are one frozen value `w` and one option `o` of Astra's
menu (a key for the left and right factors, and a part of the box of the
kept indices) such that the site function of the key, read along the path
of the slice, has a noticeable mean against the phase of the row on that
part. The site function depends only on the key, the fixed orbit and the
weight.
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

variable {n m m' d k N : ℕ} {H₀ : AddSubgroup (Vec k)}

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}

section window
variable (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) {g : Orbit N d k}
  {Φ : AffSite n N}
  (T₀ : DH.Top F H₀ (Groups.head (restrict V σ)).box L gs K₀ q
    (keepPath (Φ.perm σ) (Groups.head (restrict V σ)) (Groups.tail (restrict V σ)).base)
    (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ))
      (Groups.tail (restrict V σ)).base))
  {b Bd Lz : ℝ} (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
  (hz : 1 + ∑ t : Fin m', (V.step:ℝ) * V.len (σ (Fin.natAdd m t)) ≤ exp Lz)
  (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
  (hdim : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd)

/-- The path of the slice with frozen value `w`. -/
def slicePath (Φ : AffSite n N) (w : Pt m') : DI.Sample.Path n m :=
  keepPath ((Φ.perm σ).shift (Fin.append 0 (Groups.tail (restrict V σ)).base))
    (Groups.head (restrict V σ)) (w - (Groups.tail (restrict V σ)).base)

/-- The path of a slice visits the sites of its points. -/
lemma site_slicePath (Φ : AffSite n N) (w : Pt m') (y : Pt m) :
    site (slicePath σ V Φ w) y = Φ.eval (slicePoint V σ y w) := by
  unfold slicePath
  rw [site_keepPath,AffSite.eval_shift,AffSite.eval_perm]
  congr 1
  funext i
  show (Fin.append ((Groups.head (restrict V σ)).point y)
      (w - (Groups.tail (restrict V σ)).base) +
    Fin.append (0 : Pt m) (Groups.tail (restrict V σ)).base) (σ.symm i) =
      Fin.append ((Groups.head (restrict V σ)).point y) w (σ.symm i)
  generalize σ.symm i = t
  cases t using Fin.addCases with
  | left j => simp only [Pi.add_apply,Fin.append_left,Pi.zero_apply,add_zero]
  | right j => simp only [Pi.add_apply,Fin.append_right,Pi.sub_apply,sub_add_cancel]

/-- DS section 4 up to the choice of a menu term: an important row of the
window has, at one frozen value and on one part of the box of the kept
indices, a noticeable mean of its phase against the site function of one
key of the menu along the path of the slice. -/
theorem window_probe {Hh bm rm : ℝ} (hh : DN.Menu.Budget bm Hh rm) (hbm : b ≤ bm)
    (hn : (m:ℝ) ≤ bm)
    (htiny : DI.threshold bm ≤ Signal.tiny (12*Bd) (d + k * (m' + 1))/2)
    (h8 : 8*(L + Lz) ≤ Bd) (hH : 8*Bd ≤ Hh)
    {a : Pt N → ℝ} (ha : ∀ y, |a y| ≤ 1) {u : Pt (d + k * (m' + 1))}
    (hu : u ∈ Signal.Selection.rowsAt
      (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).test a
      (windowVar σ V T₀)) :
    ∃ w ∈ (Groups.tail (restrict V σ)).support,
      ∃ o ∈ DH.options hh (⟨d,k,F⟩ : DI.Item) (DH.whole (Groups.head (restrict V σ)).box),
        DI.threshold bm/4 ≤ ‖cavg o.2.support (fun y =>
          ((a (slicePoint V σ y w) *
            (DH.placed F Hh o.1 gs).test F (site (slicePath σ V Φ w) y) : ℝ) : ℂ) *
          wave (rowValue u (windowVar σ V T₀ (slicePoint V σ y w))))‖ := by
  obtain ⟨w,hw,Q,v₀,c,hv,hc,hs⟩ := window_slice_reading σ V T₀ hb hf hl hk hz hL hLz hL1
    hdim h8 hH ha hu
  obtain ⟨o,ho,he⟩ := DH.mode_locate hh (DH.whole_slice hh.big (Groups.head (restrict V σ)).box)
    hn (hf.increase hbm) _
    (Signal.oriented_bound hc (fun v => ha (slicePoint V σ v w))
      (fun v => windowVar σ V T₀ (slicePoint V σ v w)) u)
    hv (htiny.trans_lt hs) (A:=(⟨d,k,F⟩ : DI.Item)) (g:=gs) (P:=slicePath σ V Φ w) (Q:=Q)
  refine ⟨w,hw,o,ho,he.trans ?_⟩
  exact Signal.unrotate hc _ _ _ _
    (fun y => (DH.placed F Hh o.1 gs).test F (site (slicePath σ V Φ w) y))

end window

end DX
end FourTerm
