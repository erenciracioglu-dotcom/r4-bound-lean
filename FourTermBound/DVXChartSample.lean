module

public import FourTermBound.DVXChartContact
public import FourTermBound.DVXWindowPivotsZero
public import FourTermBound.DVXMidList

@[expose] public section

/-!
# One sample of a chart is represented by a list that does not depend on the sample

Written by Claude (step C7 for `SampleContacts`, parts C7c and C7d).
`chart_sample` joins the pivot statement of section 4 of the DS note
(`window_pivots_zero`) with `chart_represented`. The pivot frame, the
partner frequencies and the parts of the row equations are no longer
hypotheses: they come from the partner models of the keys (`hmod`), as in
step C6. The list is `midList`: the middle maps over all denominators up to
`exp L`, all frames of the height that the selection of pivots gives, all
partner frequencies that are zero or listed for a key, and the frozen
coordinates of the points of the block. It depends on the fixed pattern
`gs`, the map `K₀`, the block and the lists of the keys, and not on the
sample beyond these. The denominator is bounded by `denominator_bound_two`,
so the cap and the allowed size are two numerical hypotheses (`hcapN`,
`hdenN`).

Still hypotheses, for one sample: the structure `Top` of section 2 at the
corner of the block (`T₀`), the partner models of all keys at this sample
(`hmod`), that the sample is good and its pattern scores (`hDr`, `hscore`),
and all sizes. The size of the list is not bounded here.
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

include T₀ hb hf hl hk hz hL hLz hL1 hdim in
/-- One sample of a chart is represented by the list `midList`. -/
theorem chart_sample
    (Hb : Fin ((I.n + 32 + DS.rest p A.a) + (A.large.n + A.small.n)) → ℕ)
    (hHb : ∀ i, 0 < Hb i)
    {Hh bm rm b₀ bs Cw ε Ls : ℝ} {Mq : ℕ}
    (hh : DN.Menu.Budget bm Hh rm) (hbm : b ≤ bm) (hnb : (m:ℝ) ≤ bm)
    (htiny : DI.threshold bm ≤
      Signal.tiny (12*Bd) (Z.item.d + Z.item.k * (m' + 1))/2)
    (h8 : 8*(L + Lz) ≤ Bd) (hHh : 8*Bd ≤ Hh)
    (hVs : DI.Slice b₀ (Box.mk _ Hb hHb) V)
    (hfro : ∀ t : Fin m', (Hb (σ (Fin.natAdd m t)) : ℝ) ≤ exp bs)
    (hbs : b₀ + rm ≤ bs)
    (ha : ∀ x, |a₁ x| ≤ 1)
    {NN : DN.Menu.Key Z.item.d Z.item.k → ℕ} {ξ : ∀ j, Fin (NN j) → Fin I.n → ℝ}
    {qq : ∀ j, Fin (NN j) → ℕ}
    (hmod : ∀ j ∈ DN.Menu.keys Z.item.d Z.item.k Hh,
      PieceModel (Box.mk _ Hb hHb) Φ.eval (keyFun Z.item.F Hh gs a₁ j) bs Cw ε (ξ j)
        (qq j))
    (hqq : ∀ j i, 0 < qq j i ∧ qq j i ≤ Mq) (hM : 100 ≤ Mq)
    (hC : 0 < Cw) (hε : ε ≤ DI.threshold bm/8)
    (hloss : ((Box.mk _ Hb hHb).n:ℝ)/Mq + Cw * (16 * (Box.mk _ Hb hHb).n / Mq) ≤
      DI.threshold bm/(16*Cw))
    (hLsT : exp (-Ls) ≤ DI.threshold bm/(16*Cw)) (hcM : exp rm * (Mq:ℝ)^4 ≤ exp Ls)
    (hLs0 : 0 ≤ Ls)
    (h₀ : gs.X 0 = 0) (hr : exp (-(12*Bd/2)) ≤ DI.threshold (B p))
    (hΦ : ∀ y, Φ.eval y = Dr.R.site y)
    (ρ : Fin m' → Fin (A.large.n + A.small.n))
    (hσ : ∀ t, σ (Fin.natAdd m t) = Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ t))
    {Rg H₁ H₂ : ℝ} (hn : (m:ℝ) ≤ Ls) (hR1 : Lz ≤ Rg) (hR2 : L ≤ Rg)
    (hR3 : Bd + (11*(12*Bd) + (2*((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ)*(11*(12*Bd)) +
      (3*Ls + Lz + 1)) + 1) ≤ Rg)
    (hR4 : 2*L + 2*Lz ≤ Rg) (hH₁ : 8*(Rg+1) ≤ H₁) (hH₂ : 8*H₁ ≤ H₂)
    (hcapN : exp (2*b₀ + 1 + (4*((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ)*(11*(12*Bd)) +
      ((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ)*Ls) + L) ≤ DS.leftPrice p w)
    (hdenN : 2*b₀ + 1 + (4*((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ)*(11*(12*Bd)) +
      ((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ)*Ls) + L ≤ Menu.cost p w)
    (hV : V = Z.V) (hH : H₂ ≤ Menu.cost p w)
    (hbB : b = B p) (hDr : Dr.Good)
    (hscore : DI.threshold (B p) ≤ Z.item.score Z.V (a₁ ∘ Dr.R.site) g) :
    Segment.represented
      (midList Z.item.F gs K₀ ⌊exp L⌋₊ (11*(12*Bd))
        (freqSet (DN.Menu.keys Z.item.d Z.item.k Hh) ξ)
        (fun t => V.base (σ (Fin.natAdd m t)))
        (V.support.image fun y t => y (σ (Fin.natAdd m t)))) a₁ Dr := by
  obtain ⟨S,hS,hgood,ξ₁,wf,hfree,hpiv,⟨R⟩⟩ := window_pivots_zero (I := Box.mk _ Hb hHb)
    σ V T₀ hb hf hl hk hz hL hLz hL1 hdim hh hbm hnb htiny h8 hHh hVs hfro hbs ha hmod hqq
    hM hC hε hloss hLsT hcM hLs0
  have hBd : 0 ≤ Bd := by linarith only [hb,hl,hL1]
  have hmS : ((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ) ≤ 11*(12*Bd) := by
    linarith only [hdim,hBd]
  have hden0 := denominator_bound_two R hmS hgood hVs.step T₀.denom
  have hξ : ∀ j, ξ₁ j ∈ freqSet (DN.Menu.keys Z.item.d Z.item.k Hh) ξ := by
    intro j
    by_cases hj : j ∈ S.free
    · rw [hfree j hj]
      exact zero_mem_freqSet _ _
    · obtain ⟨-,key,hkey,i,he⟩ := hpiv j hj
      rw [he]
      exact mem_freqSet ξ hkey i
  exact chart_represented Z Dr σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ₁ wf R h₀ hr
    hS hΦ ρ hσ hLs0 hn hmS hgood (by linarith only [hBd]) hR1 hR2 hR3 hR4 hH₁ hH₂
    (hden0.trans hcapN) _ hV (hden0.trans (exp_le_exp.mpr hdenN)) hH
    (fun y hy => midMap_mem_list (topShift T₀).iso gs
      (fun t => V.base (σ (Fin.natAdd m t))) (Nat.le_floor T₀.denom) hgood hξ
      (Finset.mem_image_of_mem _ hy))
    hbB hDr hscore

end chart

end DX
end FourTerm
