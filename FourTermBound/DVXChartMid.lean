module

public import FourTermBound.DVXMidFactor
public import FourTermBound.DVXMidSel
public import FourTermBound.DVXChartRaw
public import FourTermBound.DVSampleContact

@[expose] public section

/-!
# The raw output of a window of a chart, with its middle maps named

Written by Claude (step C7 for `SampleContacts`, part C7d for one sample).
`chart_raw_mid` is `chart_raw` with the middle factor named: it is
`midFactorSel`, the middle factor read in all labels, of which the frozen
variables are the selection `ρ` (any map: the frozen variables need not be
all labels, since a label with a long side has to be kept). `chart_middle` computes the
middle map of the raw form at a point: it is `midMap` at the labels of the
point. `chart_output` then gives Astra's property `rawOutput` for the
reassembled product of a window, for a list `Y` that contains the maps
`midMap` at the frozen coordinates of the points of the block. Its
hypotheses beyond those of `chart_raw`: the block is the progression of the
window (`hV`), the denominator is at most `exp (Menu.cost p w)` (`hden`),
and the scale `H₂` of the bound of the left factor is at most
`Menu.cost p w` (`hH`). Nothing is said about the size of `Y` here.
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
open DN DN.Groups DI.Sample DT

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {A : Chart p w U}

/-- The middle map of the raw form at a point, for the middle factor
`midFactor` read in the order of the labels: it is `midMap` at the labels
of the point, taken in the order of the renaming. -/
theorem chart_middle (Z : Window A) {H₀ : AddSubgroup (Vec Z.item.k)}
    {K₀ : Vec Z.item.d →ₗ[ℝ] Vec Z.item.d}
    (hi : ∀ u v, Z.item.F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit I.n Z.item.d Z.item.k)
    (q : ℕ) {m' : ℕ} (S : DK.Frame (Z.item.d + Z.item.k * (m' + 1)))
    (ξ : Fin (Z.item.d + Z.item.k * (m' + 1)) → Fin I.n → ℝ) (c₀ : Pt m')
    (ρ : Fin m' → Fin (A.large.n + A.small.n)) {G : DS.Factors Z.outputs}
    (hG : G.middle =
      midFactorSel hi gs q S ξ c₀ ρ)
    (y : Pt ((I.n + 32 + DS.rest p A.a) + (A.large.n + A.small.n))) :
    Segment.middleMap Z G (Segment.Mark.atSample A y) =
      midMap hi gs q S ξ c₀ (fun t => y (Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ t))) := by
  funext i
  have e3 : asReal (fun j : Fin (A.large.n + A.small.n) =>
      y (Fin.natAdd (I.n + 32 + DS.rest p A.a) j)) =
      DS.Return.labels (S := Z.setup) (Segment.Mark.atSample A y).u
        (Segment.Mark.atSample A y).v :=
    label_split (I.n + 32 + DS.rest p A.a) A.large.n A.small.n y
  have hmid : Segment.middleMap Z G (Segment.Mark.atSample A y) i =
      (midFactorSel hi gs q S ξ c₀ ρ).eval
        (Fin.append (asReal i) (asReal (fun j : Fin (A.large.n + A.small.n) =>
          y (Fin.natAdd (I.n + 32 + DS.rest p A.a) j)))) := by
    rw [e3,← hG]
    rfl
  rw [hmid]
  exact midFactorSel_eval hi gs q S ξ c₀ ρ i
    (fun j => y (Fin.natAdd (I.n + 32 + DS.rest p A.a) j))

section chart
variable (Z : Window A) (Dr : Drawn A) {m m' : ℕ}
  (σ : Fin (m + m') ≃ Fin ((I.n + 32 + DS.rest p A.a) + (A.large.n + A.small.n)))
  (V : Progressions ((I.n + 32 + DS.rest p A.a) + (A.large.n + A.small.n)))
  {g : Orbit ((I.n + 32 + DS.rest p A.a) + (A.large.n + A.small.n)) Z.item.d Z.item.k}
  {Φ : AffSite I.n ((I.n + 32 + DS.rest p A.a) + (A.large.n + A.small.n))} {b : ℝ}
  {K₀ : Vec Z.item.d →ₗ[ℝ] Vec Z.item.d} {q : ℕ} {L : ℝ} {gs : Orbit I.n Z.item.d Z.item.k}
  (D₀ : DJ.Expansion Z.item.F (b^2)) (a₁ : Pt I.n → ℝ)
  (T₀ : DH.Top Z.item.F (Signal.hidden D₀ V.support (fun y => a₁ (Φ.eval y)) g.X g.Z)
    (Groups.head (restrict V σ)).box L gs K₀ q
    (keepPath (Φ.perm σ) (Groups.head (restrict V σ)) (Groups.tail (restrict V σ)).base)
    (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ))
      (Groups.tail (restrict V σ)).base))
  {Bd Lz : ℝ} (hb : 100 ≤ b) (hf : Data Z.item.F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
  (hz : 1 + ∑ t : Fin m', (V.step:ℝ) * V.len (σ (Fin.natAdd m t)) ≤ exp Lz)
  (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
  (hdim : ((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd)
  (S : DK.Frame (Z.item.d + Z.item.k * (m' + 1)))
  (ξ : Fin (Z.item.d + Z.item.k * (m' + 1)) → Fin I.n → ℝ)
  (wf : Fin (Z.item.d + Z.item.k * (m' + 1)) → Pt m') {Ls : ℝ}
  (R : ∀ j, Phase.Parts (Groups.head (restrict V σ)).box Ls (rowEquation σ V T₀ S ξ wf j))

/-- `chart_raw` with the middle factor named. -/
theorem chart_raw_mid (hΦ : ∀ y, Φ.eval y = Dr.R.site y)
    (ρ : Fin m' → Fin (A.large.n + A.small.n))
    (hσ : ∀ t, σ (Fin.natAdd m t) = Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ t))
    (c : Vec (Z.item.d + Z.item.k * (m' + 1)))
    {Bs Rg H₁ H₂ : ℝ} (hLs : 0 ≤ Ls) (hn : (m:ℝ) ≤ Ls)
    (hm : ((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ) ≤ Bs) (hg : S.good Bs) (hBs : 0 ≤ Bs)
    (hc : Bounded c 1) (hR1 : Lz ≤ Rg) (hR2 : L ≤ Rg)
    (hR3 : Bd + (Bs + (2*((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ)*Bs +
      (3*Ls + Lz + 1)) + 1) ≤ Rg)
    (hR4 : 2*L + 2*Lz ≤ Rg) (hH₁ : 8*(Rg+1) ≤ H₁) (hH₂ : 8*H₁ ≤ H₂)
    (hcap : ((V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)) : ℕ)
      : ℝ) ≤ DS.leftPrice p w) :
    ∃ (Lr : Right Z) (G : DS.Factors Z.outputs),
      Lr.q = V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)) ∧
      G.middle = midFactorSel (topShift T₀).iso gs q S ξ
        (fun t => V.base (σ (Fin.natAdd m t))) ρ ∧
      ∀ y ∈ V.support,
        (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).reassemble
            (fun y => Signal.Selection.inverse S (agreeE σ V T₀ S ξ wf R y) +
              windowConst σ V T₀ y + asReal (windowShift σ V D₀ a₁ T₀ y))
            (fun y => Signal.Selection.inverse S (-agreeY Φ ξ y))
            (fun y => Signal.Selection.inverse S (agreeN σ V T₀ S ξ wf R y)) c y =
          Segment.evalPoint Dr Z Lr G y ∧
        (Bounded (Segment.leftAt Z G (Segment.Mark.atSample A y)).1 (exp H₂/4) ∧
          Bounded (Segment.leftAt Z G (Segment.Mark.atSample A y)).2 (exp H₂/4)) := by
  obtain ⟨El,X,Y,h⟩ := window_product_mid σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ
    wf R (labelEquiv (I.n + 32 + DS.rest p A.a) A.small.n A.large.n)
    (markEquiv I.n 32 (DS.rest p A.a) (A.large.n + A.small.n))
    (markScale I.n 32 (DS.rest p A.a) (A.large.n + A.small.n) ((T p : ℕ) : ℝ)) c
    hLs hn hm hg hBs hc hR1 hR2 hR3 hR4 hH₁ hH₂
  have hq : 0 < V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)) :=
    Nat.mul_pos (pow_pos V.positive 2) (Nat.mul_pos two_pos (Nat.mul_pos
      (Nat.mul_pos (Signal.Selection.denominator_pos S) (Phase.common_pos R)) T₀.positive))
  refine ⟨⟨_,hq,hcap,X,Y⟩,⟨El,midFactorSel (topShift T₀).iso gs q S ξ
    (fun t => V.base (σ (Fin.natAdd m t))) ρ⟩,rfl,rfl,
    fun y hy => ?_⟩
  have hT : ((T p : ℕ) : ℝ) ≠ 0 := (time_pos p).ne'
  have h1 : ∀ i : Fin (I.n + 32),
      (y (Fin.castAdd (A.large.n + A.small.n) (Fin.castAdd (DS.rest p A.a) i)) : ℝ) =
        ((T p : ℕ) : ℝ) * Fin.append (Segment.Mark.atSample A y).s
          (Segment.Mark.atSample A y).e i := by
    intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact scale_div _ _ hT
    | right i =>
      rw [Fin.append_right]
      exact scale_div _ _ hT
  have h2 : ∀ i : Fin (DS.rest p A.a),
      (y (Fin.castAdd (A.large.n + A.small.n) (Fin.natAdd (I.n + 32) i)) : ℝ) =
        ((T p : ℕ) : ℝ) * (Segment.Mark.atSample A y).t i :=
    fun i => scale_div _ _ hT
  obtain ⟨hid,hbd⟩ := h y hy
    (Fin.append (Segment.Mark.atSample A y).t
      (Fin.append (Fin.append (Segment.Mark.atSample A y).s (Segment.Mark.atSample A y).e)
        (asReal (fun j : Fin (A.large.n + A.small.n) =>
          y (Fin.natAdd (I.n + 32 + DS.rest p A.a) j)))))
    (mark_point y _ _ _ h1 h2 (fun _ => rfl))
  have e3 : asReal (fun j : Fin (A.large.n + A.small.n) =>
      y (Fin.natAdd (I.n + 32 + DS.rest p A.a) j)) =
      DS.Return.labels (S := Z.setup) (Segment.Mark.atSample A y).u
        (Segment.Mark.atSample A y).v :=
    label_split (I.n + 32 + DS.rest p A.a) A.large.n A.small.n y
  have e1 : (midFactorSel (topShift T₀).iso gs q S ξ
        (fun t => V.base (σ (Fin.natAdd m t))) ρ).eval
      (Fin.append (asReal (Φ.eval y)) (asReal (fun j : Fin (A.large.n + A.small.n) =>
        y (Fin.natAdd (I.n + 32 + DS.rest p A.a) j)))) =
      (midFactor (topShift T₀).iso gs q S ξ (fun t => V.base (σ (Fin.natAdd m t)))).eval
        (Fin.append (asReal (Φ.eval y)) (asReal (fun t => y (σ (Fin.natAdd m t))))) := by
    have e0 : (fun t => y (σ (Fin.natAdd m t))) =
        fun t => y (Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ t)) := by
      funext t
      rw [hσ t]
    rw [midFactorSel_eval,midFactor_eval,e0]
    rfl
  refine ⟨hid.trans ?_,bounded_of_eq ?_ hbd⟩
  · rw [← e1,labelEquiv_args (I.n + 32 + DS.rest p A.a) A.small.n A.large.n y,e3,hΦ y]
    rfl
  · rw [e3]
    rfl

/-- The reassembled product of a window of a chart has Astra's property
`rawOutput` for every list that contains the middle maps of the points of
the block. -/
theorem chart_output (hΦ : ∀ y, Φ.eval y = Dr.R.site y)
    (ρ : Fin m' → Fin (A.large.n + A.small.n))
    (hσ : ∀ t, σ (Fin.natAdd m t) = Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ t))
    (c : Vec (Z.item.d + Z.item.k * (m' + 1)))
    {Bs Rg H₁ H₂ : ℝ} (hLs : 0 ≤ Ls) (hn : (m:ℝ) ≤ Ls)
    (hm : ((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ) ≤ Bs) (hg : S.good Bs) (hBs : 0 ≤ Bs)
    (hc : Bounded c 1) (hR1 : Lz ≤ Rg) (hR2 : L ≤ Rg)
    (hR3 : Bd + (Bs + (2*((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ)*Bs +
      (3*Ls + Lz + 1)) + 1) ≤ Rg)
    (hR4 : 2*L + 2*Lz ≤ Rg) (hH₁ : 8*(Rg+1) ≤ H₁) (hH₂ : 8*H₁ ≤ H₂)
    (hcap : ((V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)) : ℕ)
      : ℝ) ≤ DS.leftPrice p w)
    (Y : Finset (Segment.SiteMaps Z)) (hV : V = Z.V)
    (hden : ((V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)) : ℕ)
      : ℝ) ≤ exp (Menu.cost p w))
    (hH : H₂ ≤ Menu.cost p w)
    (hY : ∀ y ∈ V.support, midMap (topShift T₀).iso gs q S ξ
      (fun t => V.base (σ (Fin.natAdd m t))) (fun t => y (σ (Fin.natAdd m t))) ∈ Y) :
    Segment.rawOutput Dr Z Y
      ((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).reassemble
        (fun y => Signal.Selection.inverse S (agreeE σ V T₀ S ξ wf R y) +
          windowConst σ V T₀ y + asReal (windowShift σ V D₀ a₁ T₀ y))
        (fun y => Signal.Selection.inverse S (-agreeY Φ ξ y))
        (fun y => Signal.Selection.inverse S (agreeN σ V T₀ S ξ wf R y)) c) := by
  obtain ⟨Lr,G,hq,hG,h⟩ := chart_raw_mid Z Dr σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim
    S ξ wf R hΦ ρ hσ c hLs hn hm hg hBs hc hR1 hR2 hR3 hR4 hH₁ hH₂ hcap
  have hs : ∀ y, y ∈ Z.V.support → y ∈ V.support := fun y hy => by
    rw [hV]
    exact hy
  have hE : exp H₂/4 ≤ exp (Menu.cost p w)/4 := by
    have h0 := exp_le_exp.mpr hH
    linarith only [h0]
  have e0 : ∀ y : Pt ((I.n + 32 + DS.rest p A.a) + (A.large.n + A.small.n)),
      (fun t => y (σ (Fin.natAdd m t))) =
        fun t => y (Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ t)) := by
    intro y
    funext t
    rw [hσ t]
  refine ⟨Lr,G,⟨?_,fun y hy => ?_,fun y hy => ?_⟩,fun y hy => (h y (hs y hy)).1⟩
  · rw [hq]
    exact hden
  · show Bounded (Segment.leftAt Z G (Segment.Mark.atSample A y)).1
        (exp (Menu.cost p w)/4) ∧
      Bounded (Segment.leftAt Z G (Segment.Mark.atSample A y)).2 (exp (Menu.cost p w)/4)
    exact ⟨fun i => ((h y (hs y hy)).2.1 i).trans hE,
      fun j => ((h y (hs y hy)).2.2 j).trans hE⟩
  · rw [chart_middle Z (topShift T₀).iso gs q S ξ (fun t => V.base (σ (Fin.natAdd m t)))
      ρ hG y,← e0 y]
    exact hY y (hs y hy)

end chart

end DX
end FourTerm
