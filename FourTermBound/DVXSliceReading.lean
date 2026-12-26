module

public import FourTermBound.DVXSliceShape

@[expose] public section

/-!
# An important row of a window, read on one slice

Written by Claude (step C6 for `SampleContacts`; DS section 4, formula (6)
and "For each fixed z on the slice"). For the stacked coordinates of a
window (`windowCoords`) and a row `u` that is important for them, there is
one value `w` of the frozen variables such that, on the box of the kept
indices at frozen value `w`, the row has a noticeable mean against an
exterior pair evaluated along the fixed orbit. This is Astra's
`Shape.reading` for the slice coordinates (`sliceCoords`), which have
Astra's shape by `stack_shape`; the slice is found by `slice_pick`.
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

include hz in
/-- The frozen variables of a slice, measured from the base, are short. -/
lemma offset_bound {w : Pt m'} (hw : w ∈ (Groups.tail (restrict V σ)).support) :
    1 + ∑ t, |(((w - (Groups.tail (restrict V σ)).base) t : ℤ) : ℝ)| ≤ exp Lz := by
  have h := (frozenOffset_bound V σ
    (slicePoint_mem V σ (Groups.head (restrict V σ)).box.origin hw)).trans hz
  rw [frozenOffset_slice V σ (Groups.head (restrict V σ)).box.origin hw] at h
  exact h

/-- The stacked coordinates on the slice with frozen value `w`. -/
def sliceCoords (w : Pt m') (hw : w ∈ (Groups.tail (restrict V σ)).support) :
    Signal.Coordinates F H₀ (Groups.head (restrict V σ)).box.sites b Bd (exp (-b))
      (d + k * (m' + 1)) :=
  stackCoords (topShift T₀) id (fun _ => w - (Groups.tail (restrict V σ)).base)
    (Groups.head (restrict V σ)).box.sites hb hf hl hk (fun _ hi => hi)
    (fun _ _ => offset_bound σ V hz hw) hL hLz hL1 hdim

/-- The formula of the window at a point of a slice is the formula of the
slice coordinates. -/
lemma window_formula_slice {v : Pt m} (hv : v ∈ (Groups.head (restrict V σ)).box.sites)
    {w : Pt m'} (hw : w ∈ (Groups.tail (restrict V σ)).support)
    (u : Vec (d + k * (m' + 1))) :
    (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).test.formula
        (slicePoint V σ v w) u =
      (sliceCoords σ V T₀ hb hf hl hk hz hL hLz hL1 hdim w hw).test.formula v u := by
  have e : stackFormula (topShift T₀) (keptIndex V σ (slicePoint V σ v w))
      (frozenOffset V σ (slicePoint V σ v w)) u =
      stackFormula (topShift T₀) v (w - (Groups.tail (restrict V σ)).base) u := by
    rw [keptIndex_slice V σ hv hw,frozenOffset_slice V σ hv hw]
  exact e

/-- DS (6) on one slice, in Astra's form: an important row of the window
has, at one frozen value, a noticeable mean against an exterior pair along
the fixed orbit on the box of the kept indices. -/
theorem window_slice_reading {Hh : ℝ} (h8 : 8*(L + Lz) ≤ Bd) (hH : 8*Bd ≤ Hh)
    {a : Pt N → ℝ} (ha : ∀ y, |a y| ≤ 1) {u : Pt (d + k * (m' + 1))}
    (hu : u ∈ Signal.Selection.rowsAt
      (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).test a
      (windowVar σ V T₀)) :
    ∃ w ∈ (Groups.tail (restrict V σ)).support,
      ∃ (Q : DH.Exterior (DH.whole (Groups.head (restrict V σ)).box) Hh d k)
        (v₀ : Vec k) (c : ℂ), Bounded v₀ 1 ∧ ‖c‖ = 1 ∧
        Signal.tiny (12*Bd) (d + k * (m' + 1))/2 <
          avg (DH.whole (Groups.head (restrict V σ)).box).support (fun y =>
            Signal.oriented c (fun v => a (slicePoint V σ v w))
              (fun v => windowVar σ V T₀ (slicePoint V σ v w)) u y *
            Q.atPoint F v₀ y (DH.pointAt gs
              (site (keepPath ((Φ.perm σ).shift
                  (Fin.append 0 (Groups.tail (restrict V σ)).base))
                (Groups.head (restrict V σ))
                (w - (Groups.tail (restrict V σ)).base)) y))) := by
  obtain ⟨z,c,hz',hc,hs⟩ := Signal.select_angle hu
  obtain ⟨w,hw,hx⟩ := slice_pick V σ _ hs
  have hShape := stack_shape (topShift T₀) (w - (Groups.tail (restrict V σ)).base)
    hb hf hl hk (offset_bound σ V hz hw) hL hLz hL1 hdim h8
  obtain ⟨Q,hQ⟩ := hShape.constant_outer hH hz'
  refine ⟨w,hw,Q,?_⟩
  have he : Signal.tiny (12*Bd) (d + k * (m' + 1))/2 <
      avg (Groups.head (restrict V σ)).box.sites (fun y =>
        Signal.oriented c (fun v => a (slicePoint V σ v w))
          (fun v => windowVar σ V T₀ (slicePoint V σ v w)) u y *
        (Signal.projected F H₀).F
          (Q.evaluate F y (DH.pointAt gs
            (site (keepPath ((Φ.perm σ).shift
                (Fin.append 0 (Groups.tail (restrict V σ)).base))
              (Groups.head (restrict V σ))
              (w - (Groups.tail (restrict V σ)).base)) y))).1
          (Q.evaluate F y (DH.pointAt gs
            (site (keepPath ((Φ.perm σ).shift
                (Fin.append 0 (Groups.tail (restrict V σ)).base))
              (Groups.head (restrict V σ))
              (w - (Groups.tail (restrict V σ)).base)) y))).2) := by
    refine hx.trans_eq (avg.congr ?_)
    intro y hy
    have h1 := (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1
      hdim).test.apply (slicePoint_mem V σ hy hw) z
    have h2 := window_formula_slice σ V T₀ hb hf hl hk hz hL hLz hL1 hdim hy hw z
    have h3 := hQ y hy
    show Signal.oriented c a (windowVar σ V T₀) u (slicePoint V σ y w) *
      ((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1
        hdim).test.test (slicePoint V σ y w)).F 0 z = _
    rw [h1,h2]
    exact congrArg (fun r : ℝ => Signal.oriented c a (windowVar σ V T₀) u
      (slicePoint V σ y w) * r) h3
  obtain ⟨v,hv,hr⟩ := Signal.pick F H₀
    (fun y => (Q.evaluate F y (DH.pointAt gs
      (site (keepPath ((Φ.perm σ).shift
          (Fin.append 0 (Groups.tail (restrict V σ)).base))
        (Groups.head (restrict V σ))
        (w - (Groups.tail (restrict V σ)).base)) y))).1)
    (fun y => (Q.evaluate F y (DH.pointAt gs
      (site (keepPath ((Φ.perm σ).shift
          (Fin.append 0 (Groups.tail (restrict V σ)).base))
        (Groups.head (restrict V σ))
        (w - (Groups.tail (restrict V σ)).base)) y))).2)
    ⟨_,(Groups.head (restrict V σ)).box.origin⟩
    (fun y _ => Signal.oriented_bound hc (fun v => ha _) _ _ y) he
  refine ⟨v,c,hv,hc,?_⟩
  rw [DH.whole_support]
  simp only [DH.Exterior.shifted]
  exact hr

end window

end DX
end FourTerm
