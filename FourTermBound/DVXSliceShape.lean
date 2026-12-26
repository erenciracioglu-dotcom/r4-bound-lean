module

public import FourTermBound.DVXSlicePick
public import FourTermBound.DVDHOuterPair
public import FourTermBound.DVModeRead

@[expose] public section

/-!
# The stacked coordinates on one slice have Astra's shape

Written by Claude (step C6 for `SampleContacts`; DS section 4, "For each
fixed z on the slice"). On the points with one frozen value the stacked
inserted map does not change from point to point, so the stacked
coordinates of `DVXStackCoords`, read on the box of the kept indices, have
the structure `DH.Shape` that Astra's files for the simpler sampling rule
start from: a polynomial left factor, one fixed map of inserted directions,
the fixed orbit along the path of the slice. `window_slice_reading` is the
statement of Astra's `Shape.reading` for an important row of a window: on
one slice, the row has a noticeable mean against an exterior pair.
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

variable {n m m' d k N : ℕ} {H₀ : AddSubgroup (Vec k)} {β : Type}

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}
  {Hs : Fin m → ℕ} {hs : ∀ j, 0 < Hs j}

section general
variable {Φ : AffSite n (m + m')} {W : Progressions m} {g : Orbit (m + m') d k}

/-- The formula of the stacked coordinates at kept index `v` and frozen
value `z`. -/
def stackFormula
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (v : Pt m) (z : Pt m') (u : Vec (d + k * (m' + 1))) : Signal.Pair d k :=
  (stackInsertion z q T₀.iso).place (topLeft T₀ v z)
    (DH.pointAt gs (site (windowPath Φ W) (Fin.append v z)))
    (DQ.pair q (T₀.rat.U v) (T₀.rat.V v)) u

lemma stackCoords_formula
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (vOf : β → Pt m) (zOf : β → Pt m') (s : Finset β) {b Bd Lz : ℝ}
    (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
    (hv : ∀ i ∈ s, vOf i ∈ (⟨m,Hs,hs⟩ : Box).sites)
    (hz : ∀ i ∈ s, 1 + ∑ t, |(zOf i t : ℝ)| ≤ exp Lz)
    (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
    (hdim : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd) (i : β) (u : Vec (d + k * (m' + 1))) :
    (stackCoords T₀ vOf zOf s hb hf hl hk hv hz hL hLz hL1 hdim).test.formula i u =
      stackFormula T₀ (vOf i) (zOf i) u := rfl

/-- On one slice the stacked coordinates have the shape of DH. -/
theorem stack_shape
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (z : Pt m') {b Bd Lz : ℝ}
    (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
    (hz : 1 + ∑ t, |(z t : ℝ)| ≤ exp Lz)
    (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
    (hdim : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd) (h8 : 8*(L + Lz) ≤ Bd) :
    DH.Shape (stackCoords T₀ id (fun _ => z) (⟨m,Hs,hs⟩ : Box).sites hb hf hl hk
        (fun _ hi => hi) (fun _ _ => hz) hL hLz hL1 hdim)
      gs (keepPath Φ W z) ((DH.expand k q K₀).comp (evStack z)) := by
  have hz0 : 0 ≤ Lz := by
    have h1 : (1:ℝ) ≤ exp Lz :=
      (le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => abs_nonneg _)).trans hz
    rw [← exp_zero] at h1
    exact exp_le_exp.mp h1
  have hL0 : 0 ≤ L := by linarith only [hb,hl]
  refine ⟨⟨DH.product F.G (DH.still m
      ((gapOrbit (topRounded T₀) (topComposed T₀)).X (Fin.append 0 z),0)) T₀.e,
      fun y => ?_⟩,fun _ => rfl,fun y => ?_,fun y hy => ?_,?_,
      fun t' x y h => T₀.rat.compat t' x y h⟩
  · show F.G.prod ((gapOrbit (topRounded T₀) (topComposed T₀)).X (Fin.append y z),0)
        (DH.pointAt T₀.e y) =
      F.G.prod ((gapOrbit (topRounded T₀) (topComposed T₀)).X (Fin.append 0 z),0)
        (DH.pointAt T₀.e y)
    rw [gap_at,gap_at]
  · show DH.pointAt gs (site (windowPath Φ W) (Fin.append y z)) =
      DH.pointAt gs (site (keepPath Φ W z) y)
    rw [site_windowPath,site_keepPath]
  · have hx : Phase.InRange
        (((gapOrbit (topRounded T₀) (topComposed T₀)).X (Fin.append y z),(0 : Vec k)) :
          Signal.Pair d k) (L + Lz) := by
      refine ⟨fun j => ?_,fun _ => ?_⟩
      · have h1 := rounded_gap_bound F.G (indexOrbit g W) (topComposed T₀) y z j
        exact (h1.trans hz).trans (exp_le_exp.mpr (by linarith only [hL0]))
      · simp only [Pi.zero_apply,abs_zero]
        exact (exp_pos _).le
    have hy' : Phase.InRange (DH.pointAt T₀.e y) (L + Lz) :=
      (T₀.small y hy).expand (by linarith only [hz0])
    have hg := Phase.growth hf (by linarith only [hl,hz0] : b ≤ L + Lz) h8 hx hy'
    have he : exp Bd/4 ≤ exp Bd := by linarith only [exp_pos Bd]
    exact ⟨fun j => (hg.1 j).trans he,fun j => (hg.2 j).trans he⟩
  · exact T₀.denom.trans (exp_le_exp.mpr (by linarith only [hL1]))

end general

end DX
end FourTerm
