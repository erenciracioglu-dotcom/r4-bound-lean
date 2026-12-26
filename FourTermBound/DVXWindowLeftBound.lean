module

public import FourTermBound.DVXWindowLeft
public import FourTermBound.DVXLeftSplit
public import FourTermBound.DVXLeftVarRange
public import FourTermBound.DVXConstRange

@[expose] public section

/-!
# The size of the left factor of a window

Written by Claude (step C7 for `SampleContacts`, part C7b, the bounds). The
left factor of a window is the left orbit at the index variables of the
point (`window_left`). Here both its parts are bounded by an exponential
divided by four at every point of the block, the form of the condition
`values` of `RawBounds`. The four ranges of `left_orbit_bound` come from:
the bound of the rounded gap of step C5 (`rounded_gap_bound`) and the size
of the frozen offsets (`window_gap_range`); the field `small` of the
structure `Top` (`window_e_range`); the size of the stacked inserted map
(`stack_size`) with `left_var_bound` (`window_var_range`); and
`const_range` (`window_const_range`). The sizes `Rg`, `H₁`, `H₂` and the
size `Bs` of the pivot frame are free, with explicit conditions.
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

/-- The rounded gap of a structure `Top` is bounded by the size of the
frozen variables. -/
lemma topRounded_gap {H₀ : AddSubgroup (Vec k)} {Hs : Fin m → ℕ} {hs : ∀ j, 0 < Hs j}
    {Φ : AffSite n (m + m')} {W : Progressions m} {g : Orbit (m + m') d k}
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (v : Pt m) (z : Pt m') (i : Fin d) :
    |(gapOrbit (topRounded T₀) (topComposed T₀)).X (Fin.append v z) i| ≤
      1 + ∑ t, |(z t : ℝ)| :=
  rounded_gap_bound F.G (indexOrbit g W) (topComposed T₀) v z i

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

include hz in
/-- The first part: the rounded gap. -/
theorem window_gap_range {y : Pt N} (hy : y ∈ V.support) {Rg : ℝ} (hR1 : Lz ≤ Rg) :
    Bounded ((gapOrbit (topRounded (topShift T₀)) (topComposed (topShift T₀))).X
      (Fin.append (keptIndex V σ y) (frozenOffset V σ y))) (exp Rg) := by
  have hzy : 1 + ∑ t, |(frozenOffset V σ y t : ℝ)| ≤ exp Lz :=
    (frozenOffset_bound V σ hy).trans hz
  intro i
  exact le_trans (le_trans (topRounded_gap (topShift T₀) (keptIndex V σ y)
    (frozenOffset V σ y) i) hzy) (exp_le_exp.mpr hR1)

/-- The second part: the point of the orbit `e` of the structure `Top`. -/
theorem window_e_range {y : Pt N} (hy : y ∈ V.support) {Rg : ℝ} (hR2 : L ≤ Rg) :
    Phase.InRange (DH.pointAt (topShift T₀).e (keptIndex V σ y)) Rg :=
  ((topShift T₀).small (keptIndex V σ y)
    (keptIndex_mem V σ hy _ _ (fun _ => le_rfl))).expand hR2

include hf hl hk hz hL in
/-- The third part: the stacked inserted map at the bounded part of the
left variable. -/
theorem window_var_range (c : Vec (d + k * (m' + 1))) {y : Pt N} (hy : y ∈ V.support)
    {Bs Rg : ℝ} (hLs : 0 ≤ Ls) (hn : (m:ℝ) ≤ Ls)
    (hm : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ Bs) (hg : S.good Bs) (hBs : 0 ≤ Bs)
    (hc : Bounded c 1)
    (hR3 : Bd + (Bs + (2*((d + k * (m' + 1) : ℕ) : ℝ)*Bs + (3*Ls + Lz + 1)) + 1) ≤ Rg) :
    Phase.InRange ((stackInsertion (frozenOffset V σ y) q (topShift T₀).iso).J
      (Signal.Selection.inverse S
          (errVec R (fun j => cornerValue σ V Φ (ξ j)) (fun j => frozenCoef σ Φ (ξ j))
            (Fin.append (keptIndex V σ y) (frozenOffset V σ y))) + c)) Rg := by
  have hp : 0 ≤ L := by linarith only [hf.large,hl]
  have hzy : 1 + ∑ t, |(frozenOffset V σ y t : ℝ)| ≤ exp Lz :=
    (frozenOffset_bound V σ hy).trans hz
  have hsize := stack_size hk hp (topShift T₀).denom (le_refl (2*L))
    (frozenOffset V σ y) hzy hL (topShift T₀).iso
  have hu := left_var_bound R S (fun j => cornerValue σ V Φ (ξ j))
    (fun j => frozenCoef σ Φ (ξ j)) c (keptIndex_mem V σ hy _ _ (fun _ => le_rfl))
    (frozenOffset V σ y) hLs hn hzy hm hg hBs hc
  exact (insert_range _ hsize hu).expand hR3

include hf hl hk hz in
/-- The fourth part: the image of the rounded constant. -/
theorem window_const_range {y : Pt N} (hy : y ∈ V.support) {Rg : ℝ}
    (hR4 : 2*L + 2*Lz ≤ Rg) :
    Phase.InRange ((K₀ ((q:ℝ) • fun i => Int.fract ((q:ℝ)⁻¹ * (topShift T₀).θ 0 i)),
      fun i => quadFract
        (lowerQuad F.G (topRounded (topShift T₀)) (topComposed (topShift T₀)) i)
        (frozenOffset V σ y)) : Signal.Pair d k) Rg := by
  have hp : 0 ≤ L := by linarith only [hf.large,hl]
  have hzy : 1 + ∑ t, |(frozenOffset V σ y t : ℝ)| ≤ exp Lz :=
    (frozenOffset_bound V σ hy).trans hz
  exact (const_range hk hp (topShift T₀).denom
    (fun i => lowerQuad F.G (topRounded (topShift T₀)) (topComposed (topShift T₀)) i)
    ((topShift T₀).θ 0) (frozenOffset V σ y) hzy).expand hR4

include hf hl hk hz hL in
/-- Both parts of the left orbit of a window are bounded by an exponential
divided by four at the index variables of every point of the block. -/
theorem window_left_bound_at (c : Vec (d + k * (m' + 1))) {y : Pt N} (hy : y ∈ V.support)
    {Bs Rg H₁ H₂ : ℝ} (hLs : 0 ≤ Ls) (hn : (m:ℝ) ≤ Ls)
    (hm : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ Bs) (hg : S.good Bs) (hBs : 0 ≤ Bs)
    (hc : Bounded c 1) (hR1 : Lz ≤ Rg) (hR2 : L ≤ Rg)
    (hR3 : Bd + (Bs + (2*((d + k * (m' + 1) : ℕ) : ℝ)*Bs + (3*Ls + Lz + 1)) + 1) ≤ Rg)
    (hR4 : 2*L + 2*Lz ≤ Rg) (hH₁ : 8*(Rg+1) ≤ H₁) (hH₂ : 8*H₁ ≤ H₂) :
    Bounded (DH.pointAt
        (leftOrbit (J := (Groups.head (restrict V σ)).box) F.G
          (topRounded (topShift T₀)) (topComposed (topShift T₀)) (topShift T₀).e q K₀
          ((topShift T₀).θ 0) S R (fun j => cornerValue σ V Φ (ξ j))
          (fun j => frozenCoef σ Φ (ξ j)) c)
        (Fin.append (keptIndex V σ y) (frozenOffset V σ y))).1 (exp H₂/4) ∧
      Bounded (DH.pointAt
        (leftOrbit (J := (Groups.head (restrict V σ)).box) F.G
          (topRounded (topShift T₀)) (topComposed (topShift T₀)) (topShift T₀).e q K₀
          ((topShift T₀).θ 0) S R (fun j => cornerValue σ V Φ (ξ j))
          (fun j => frozenCoef σ Φ (ξ j)) c)
        (Fin.append (keptIndex V σ y) (frozenOffset V σ y))).2 (exp H₂/4) :=
  left_orbit_bound (J := (Groups.head (restrict V σ)).box) (topShift T₀).iso hf
    (topRounded (topShift T₀)) (topComposed (topShift T₀)) (topShift T₀).e q
    (topShift T₀).θ S R (fun j => cornerValue σ V Φ (ξ j))
    (fun j => frozenCoef σ Φ (ξ j)) c (keptIndex V σ y) (frozenOffset V σ y)
    (hl.trans hR2) (window_gap_range σ V D₀ a₁ T₀ hz hy hR1)
    (window_e_range σ V D₀ a₁ T₀ hy hR2)
    (window_var_range σ V D₀ a₁ T₀ hf hl hk hz hL S ξ wf R c hy hLs hn hm hg hBs hc hR3)
    (window_const_range σ V D₀ a₁ T₀ hf hl hk hz hy hR4) hH₁ hH₂
end window

end DX
end FourTerm
