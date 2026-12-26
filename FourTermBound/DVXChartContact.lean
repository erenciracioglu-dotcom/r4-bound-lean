module

public import FourTermBound.DVXChartMid
public import FourTermBound.DVXWindowShift

@[expose] public section

/-!
# One sample of a chart is represented

Written by Claude (step C7 for `SampleContacts`, part C7d: one sample).
`chart_contact` joins `window_contact_shift` (the contact statement of
step C6 with the whole-number shift `windowShift`) and `chart_output` (the
reassembled product has Astra's property `rawOutput`): the contact of the
block with the output property `rawOutput Dr Z Y`. `chart_represented` puts
this in the form of Astra's definition `represented Y a₁ Dr` for the sample
`Dr`, with the level `b` of the window data equal to `B p`, the goodness of
the sample and the score of its pattern as hypotheses.

What is still assumed here, for one sample: the structure `Top` of
section 2 at the corner of the block (`T₀`), the pivot frame `S` with its
basis property (`hS`), the parts `R` of the row equations of section 4,
the numbering of the frozen variables by the labels (`ρ`, `hσ`), the site
map (`hΦ`), the sizes (`hz` to `hdim`, `hLs` to `hH₂`, `hr`, `hcap`,
`hden`, `hH`), and that the list `Y` contains the middle maps `midMap` of
the points of the block (`hY`). None of them is discharged in this file.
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

/-- The contact of a block of a chart with the output property `rawOutput`. -/
theorem chart_contact (h₀ : gs.X 0 = 0) {r : ℝ} (hr : exp (-(12*Bd/2)) ≤ r)
    (hS : Signal.Selection.Basis (Signal.Selection.rowsAt
      (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).test
      (fun y => a₁ (Φ.eval y)) (windowVar σ V T₀)) S)
    (hΦ : ∀ y, Φ.eval y = Dr.R.site y)
    (ρ : Fin m' → Fin (A.large.n + A.small.n))
    (hσ : ∀ t, σ (Fin.natAdd m t) = Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ t))
    {Bs Rg H₁ H₂ : ℝ} (hLs : 0 ≤ Ls) (hn : (m:ℝ) ≤ Ls)
    (hm : ((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ) ≤ Bs) (hg : S.good Bs) (hBs : 0 ≤ Bs)
    (hR1 : Lz ≤ Rg) (hR2 : L ≤ Rg)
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
    Signal.Contact b r Z.item.F V.support (fun y => a₁ (Φ.eval y)) g.X g.Z
      (Segment.rawOutput Dr Z Y) :=
  window_contact_shift σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ wf R h₀ hr hS
    (windowShift σ V D₀ a₁ T₀) (ok := Segment.rawOutput Dr Z Y)
    (fun c hc => chart_output Z Dr σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ wf R
      hΦ ρ hσ c hLs hn hm hg hBs hc hR1 hR2 hR3 hR4 hH₁ hH₂ hcap Y hV hden hH hY)

/-- One sample of a chart is represented, in the sense of the definition
`represented` of the note on the samples. -/
theorem chart_represented (h₀ : gs.X 0 = 0)
    (hr : exp (-(12*Bd/2)) ≤ DI.threshold (B p))
    (hS : Signal.Selection.Basis (Signal.Selection.rowsAt
      (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).test
      (fun y => a₁ (Φ.eval y)) (windowVar σ V T₀)) S)
    (hΦ : ∀ y, Φ.eval y = Dr.R.site y)
    (ρ : Fin m' → Fin (A.large.n + A.small.n))
    (hσ : ∀ t, σ (Fin.natAdd m t) = Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ t))
    {Bs Rg H₁ H₂ : ℝ} (hLs : 0 ≤ Ls) (hn : (m:ℝ) ≤ Ls)
    (hm : ((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ) ≤ Bs) (hg : S.good Bs) (hBs : 0 ≤ Bs)
    (hR1 : Lz ≤ Rg) (hR2 : L ≤ Rg)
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
      (fun t => V.base (σ (Fin.natAdd m t))) (fun t => y (σ (Fin.natAdd m t))) ∈ Y)
    (hbB : b = B p) (hgood : Dr.Good)
    (hscore : DI.threshold (B p) ≤ Z.item.score Z.V (a₁ ∘ Dr.R.site) g) :
    Segment.represented Y a₁ Dr := by
  have hcon := chart_contact Z Dr σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ wf R h₀
    hr hS hΦ ρ hσ hLs hn hm hg hBs hR1 hR2 hR3 hR4 hH₁ hH₂ hcap Y hV hden hH hY
  have e1 : (fun y => a₁ (Φ.eval y)) = a₁ ∘ Dr.R.site := by
    funext y
    show a₁ (Φ.eval y) = a₁ (Dr.R.site y)
    rw [hΦ y]
  rw [e1,hV,hbB] at hcon
  exact ⟨hgood,g,hscore,hcon⟩

end chart

end DX
end FourTerm
