module

public import FourTermBound.DVXChartSample
public import FourTermBound.DVXKeepFactor

@[expose] public section

/-!
# One sample, in the form in which sections 2 and 4 deliver their inputs

Written by Claude (step C7 for `SampleContacts`, the connection to section 2
of the DS note). `chart_sample` is restated for the objects that the earlier
steps produce: the block is the block of the window, the renaming of the
variables is `frontEquiv keep` for a set `keep` of kept variables, the site
map is the one of the sample (`siteOf`), the structure `Top` is the one that
`sub_top` gives (at the corner of the block, with the function read along
the sample written as `a₁ ∘ Dr.R.site`), and the partner models are those of
`affine_partner_model` (on the box of the chart, with the site of the
sample). `PieceModel.mono`: a partner model stays one when its error is
enlarged, so that one error bound can serve all keys.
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

/-- A partner model stays one when its error is enlarged. -/
theorem PieceModel.mono {J : Box} {nS : ℕ} {site : Pt J.n → Pt nS} {g : Pt nS → ℂ}
    {bs Cw ε ε' : ℝ} {N : ℕ} {ξ : Fin N → Fin nS → ℝ} {q : Fin N → ℕ}
    (hC : 0 < Cw) (hε : ε ≤ ε') (h : PieceModel J site g bs Cw ε ξ q) :
    PieceModel J site g bs Cw ε' ξ q := by
  have key : ∀ X : ℝ, (X - ε') / Cw ≤ (X - ε) / Cw := fun X => by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith only [hε]) (inv_nonneg.mpr hC.le)
  intro V hV χ hχ hlt
  obtain ⟨i,hi⟩ := h V hV χ hχ (lt_of_le_of_lt hε hlt)
  refine ⟨i,fun M Q hM => ?_⟩
  have hd := key ‖cavg V.support (fun z => g (site z) * χ z)‖
  obtain ⟨x,hx,hb⟩ := hi M Q (lt_of_lt_of_le hM hd)
  exact ⟨x,hx,by linarith only [hb,hd]⟩

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {A : Chart p w U}

/-- The affine site map of a sample is its site. -/
theorem siteOf_eval (R : Spatial A) (y : Pt A.total) : (siteOf R).eval y = R.site y := rfl

/-- `chart_sample` for the block of the window, the renaming `frontEquiv keep`
and the site map of the sample. -/
theorem matched_sample (Z : Window A) (Dr : Drawn A) (keep : Fin A.total → Prop)
    {g : Orbit A.total Z.item.d Z.item.k} {b : ℝ}
    {K₀ : Vec Z.item.d →ₗ[ℝ] Vec Z.item.d} {q : ℕ} {L : ℝ} {gs : Orbit I.n Z.item.d Z.item.k}
    (D₀ : DJ.Expansion Z.item.F (b^2)) (a₁ : Pt I.n → ℝ)
    (T₀ : DH.Top Z.item.F (Signal.hidden D₀ Z.V.support (a₁ ∘ Dr.R.site) g.X g.Z)
      (Groups.head (restrict Z.V (frontEquiv keep))).box L gs K₀ q
      (keepPath ((siteOf Dr.R).perm (frontEquiv keep))
        (Groups.head (restrict Z.V (frontEquiv keep)))
        (Groups.tail (restrict Z.V (frontEquiv keep))).base)
      (keepOrbit (permOrbit g (frontEquiv keep))
        (Groups.head (restrict Z.V (frontEquiv keep)))
        (Groups.tail (restrict Z.V (frontEquiv keep))).base))
    {Bd Lz : ℝ} (hb : 100 ≤ b) (hf : Data Z.item.F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
    (hz : 1 + ∑ t : Fin (frozenCount keep),
      (Z.V.step:ℝ) * Z.V.len (frontEquiv keep (Fin.natAdd (keptCount keep) t)) ≤ exp Lz)
    (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
    (hdim : ((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ) ≤ 12*Bd)
    {Hh bm rm bs Cw ε Ls : ℝ} {Mq : ℕ}
    (hh : DN.Menu.Budget bm Hh rm) (hbm : b ≤ bm) (hnb : (keptCount keep:ℝ) ≤ bm)
    (htiny : DI.threshold bm ≤
      Signal.tiny (12*Bd) (Z.item.d + Z.item.k * (frozenCount keep + 1))/2)
    (h8 : 8*(L + Lz) ≤ Bd) (hHh : 8*Bd ≤ Hh)
    (hfro : ∀ t : Fin (frozenCount keep),
      (A.sides (frontEquiv keep (Fin.natAdd (keptCount keep) t)) : ℝ) ≤ exp bs)
    (hbs : B p + rm ≤ bs)
    (ha : ∀ x, |a₁ x| ≤ 1)
    {NN : DN.Menu.Key Z.item.d Z.item.k → ℕ} {ξ : ∀ j, Fin (NN j) → Fin I.n → ℝ}
    {qq : ∀ j, Fin (NN j) → ℕ}
    (hmod : ∀ j ∈ DN.Menu.keys Z.item.d Z.item.k Hh,
      PieceModel A.box Dr.R.site (keyFun Z.item.F Hh gs a₁ j) bs Cw ε (ξ j) (qq j))
    (hqq : ∀ j i, 0 < qq j i ∧ qq j i ≤ Mq) (hM : 100 ≤ Mq)
    (hC : 0 < Cw) (hε : ε ≤ DI.threshold bm/8)
    (hloss : (A.total:ℝ)/Mq + Cw * (16 * A.total / Mq) ≤ DI.threshold bm/(16*Cw))
    (hLsT : exp (-Ls) ≤ DI.threshold bm/(16*Cw)) (hcM : exp rm * (Mq:ℝ)^4 ≤ exp Ls)
    (hLs0 : 0 ≤ Ls)
    (h₀ : gs.X 0 = 0) (hr : exp (-(12*Bd/2)) ≤ DI.threshold (B p))
    (ρ : Fin (frozenCount keep) → Fin (A.large.n + A.small.n))
    (hσ : ∀ t, frontEquiv keep (Fin.natAdd (keptCount keep) t) =
      Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ t))
    {Rg H₁ H₂ : ℝ} (hn : (keptCount keep:ℝ) ≤ Ls) (hR1 : Lz ≤ Rg) (hR2 : L ≤ Rg)
    (hR3 : Bd + (11*(12*Bd) +
      (2*((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ)*(11*(12*Bd)) +
      (3*Ls + Lz + 1)) + 1) ≤ Rg)
    (hR4 : 2*L + 2*Lz ≤ Rg) (hH₁ : 8*(Rg+1) ≤ H₁) (hH₂ : 8*H₁ ≤ H₂)
    (hcapN : exp (2*B p + 1 +
      (4*((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ)*(11*(12*Bd)) +
      ((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ)*Ls) + L) ≤ DS.leftPrice p w)
    (hdenN : 2*B p + 1 +
      (4*((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ)*(11*(12*Bd)) +
      ((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ)*Ls) + L ≤ Menu.cost p w)
    (hH : H₂ ≤ Menu.cost p w)
    (hbB : b = B p) (hDr : Dr.Good)
    (hscore : DI.threshold (B p) ≤ Z.item.score Z.V (a₁ ∘ Dr.R.site) g) :
    Segment.represented
      (midList Z.item.F gs K₀ ⌊exp L⌋₊ (11*(12*Bd))
        (freqSet (DN.Menu.keys Z.item.d Z.item.k Hh) ξ)
        (fun t => Z.V.base (frontEquiv keep (Fin.natAdd (keptCount keep) t)))
        (Z.V.support.image fun y t => y (frontEquiv keep (Fin.natAdd (keptCount keep) t))))
      a₁ Dr := by
  have e1 : (siteOf Dr.R).eval = Dr.R.site := funext fun y => siteOf_eval Dr.R y
  have e2 : (fun y => a₁ ((siteOf Dr.R).eval y)) = a₁ ∘ Dr.R.site :=
    funext fun y => congrArg a₁ (siteOf_eval Dr.R y)
  have T₁ : DH.Top Z.item.F
      (Signal.hidden D₀ Z.V.support (fun y => a₁ ((siteOf Dr.R).eval y)) g.X g.Z)
      (Groups.head (restrict Z.V (frontEquiv keep))).box L gs K₀ q
      (keepPath ((siteOf Dr.R).perm (frontEquiv keep))
        (Groups.head (restrict Z.V (frontEquiv keep)))
        (Groups.tail (restrict Z.V (frontEquiv keep))).base)
      (keepOrbit (permOrbit g (frontEquiv keep))
        (Groups.head (restrict Z.V (frontEquiv keep)))
        (Groups.tail (restrict Z.V (frontEquiv keep))).base) := by
    rw [e2]
    exact T₀
  have hmod' : ∀ j ∈ DN.Menu.keys Z.item.d Z.item.k Hh,
      PieceModel A.box (siteOf Dr.R).eval (keyFun Z.item.F Hh gs a₁ j) bs Cw ε (ξ j)
        (qq j) := by
    rw [e1]
    exact hmod
  exact chart_sample Z Dr (frontEquiv keep) Z.V D₀ a₁ T₁ hb hf hl hk hz hL hLz hL1 hdim
    A.sides A.side_pos hh hbm hnb htiny h8 hHh Z.fits hfro hbs ha hmod' hqq hM hC hε hloss
    hLsT hcM hLs0 h₀ hr (siteOf_eval Dr.R) ρ hσ hn hR1 hR2 hR3 hR4 hH₁ hH₂ hcapN hdenN rfl hH
    hbB hDr hscore

end DX
end FourTerm
