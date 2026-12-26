module

public import FourTermBound.DVXKeysPartner
public import FourTermBound.DVXPartner

@[expose] public section

/-!
# From one sample to a share of the samples

Written by Claude (step C7 for `SampleContacts`, the probability bound in its
general form). `rule_keep`: under a sampling rule, if an event `M` together
with a small value of a nonnegative error function `u` implies an event
`Rp`, then the weight of `Rp` is at least the weight of `M` minus (mean of
`u`) / (allowed error). `matched_contacts`: for a window of a chart and any
sampling rule on its samples, suppose that

* at every sample with the property `Mt` (matched with the fixed system of
  section 2) the structure `Top` holds at the corner of the block with one
  fixed pattern `gs` and one fixed map `K₀`,
* the partner models of all keys hold at every sample with fixed lists and
  one error function `u` of mean at most `e`,
* the samples that are good, have an orbit that scores, and have `Mt` for
  that orbit, have weight at least `c`.

Then the samples that are represented by the one list `midList` (Astra's
`represented`) have weight at least `c - e / (threshold / 8)`. All sizes are
hypotheses, as in `matched_sample`.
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

/-- An event that holds on `M` wherever a nonnegative error function is small
keeps the weight of `M` up to the Markov bound. -/
theorem rule_keep {α : Type} (Q : Rule α) {u : α → ℝ} (hu : ∀ i ∈ Q.nodes, 0 ≤ u i)
    {e x : ℝ} (hx : 0 < x) (he : Q.apply u ≤ e) {M Rp : α → Prop}
    (h : ∀ i ∈ Q.nodes, M i → u i ≤ x → Rp i) : Q.prob M - e / x ≤ Q.prob Rp := by
  have hm := rule_markov Q hu x
  have hbad : Q.prob (fun i => x < u i) ≤ e / x := by
    rw [le_div_iff₀ hx,mul_comm]
    exact hm.trans he
  have hd := Rule.discard Q M (fun i => x < u i)
  have hmono : Q.prob (fun i => M i ∧ ¬ x < u i) ≤ Q.prob Rp :=
    Rule.prob_mono fun i hi hh => h i hi hh.1 (not_lt.mp hh.2)
  linarith only [hbad,hd,hmono]

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {A : Chart p w U}

/-- The samples represented by the one list `midList` keep the weight of the
matched samples, up to the Markov bound for the partner models. -/
theorem matched_contacts (Q : Rule (Drawn A)) (Z : Window A) (keep : Fin A.total → Prop)
    {b : ℝ} {K₀ : Vec Z.item.d →ₗ[ℝ] Vec Z.item.d} {L : ℝ}
    {gs : Orbit I.n Z.item.d Z.item.k}
    (D₀ : DJ.Expansion Z.item.F (b^2)) (a₁ : Pt I.n → ℝ)
    (Mt : Drawn A → Orbit A.total Z.item.d Z.item.k → Prop)
    (hTop : ∀ (R : Drawn A) (g : Orbit A.total Z.item.d Z.item.k), Mt R g → ∃ q : ℕ,
      Nonempty (DH.Top Z.item.F (Signal.hidden D₀ Z.V.support (a₁ ∘ R.R.site) g.X g.Z)
        (Groups.head (restrict Z.V (frontEquiv keep))).box L gs K₀ q
        (keepPath ((siteOf R.R).perm (frontEquiv keep))
          (Groups.head (restrict Z.V (frontEquiv keep)))
          (Groups.tail (restrict Z.V (frontEquiv keep))).base)
        (keepOrbit (permOrbit g (frontEquiv keep))
          (Groups.head (restrict Z.V (frontEquiv keep)))
          (Groups.tail (restrict Z.V (frontEquiv keep))).base)))
    {Bd Lz : ℝ} (hb : 100 ≤ b) (hf : Data Z.item.F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
    (hz : 1 + ∑ t : Fin (frozenCount keep),
      (Z.V.step:ℝ) * Z.V.len (frontEquiv keep (Fin.natAdd (keptCount keep) t)) ≤ exp Lz)
    (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
    (hdim : ((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ) ≤ 12*Bd)
    {Hh bm rm bs Cw Ls : ℝ} {Mq : ℕ}
    (hh : DN.Menu.Budget bm Hh rm) (hbm : b ≤ bm) (hnb : (keptCount keep:ℝ) ≤ bm)
    (htiny : DI.threshold bm ≤
      Signal.tiny (12*Bd) (Z.item.d + Z.item.k * (frozenCount keep + 1))/2)
    (h8 : 8*(L + Lz) ≤ Bd) (hHh : 8*Bd ≤ Hh)
    (hfro : ∀ t : Fin (frozenCount keep),
      (A.sides (frontEquiv keep (Fin.natAdd (keptCount keep) t)) : ℝ) ≤ exp bs)
    (hbs : B p + rm ≤ bs)
    (ha : ∀ x, |a₁ x| ≤ 1)
    {NN : DN.Menu.Key Z.item.d Z.item.k → ℕ} {ξ : ∀ j, Fin (NN j) → Fin I.n → ℝ}
    {qq : ∀ j, Fin (NN j) → ℕ} {u : Drawn A → ℝ} {e : ℝ}
    (hu0 : ∀ R ∈ Q.nodes, 0 ≤ u R) (hu : Q.apply u ≤ e)
    (hmod : ∀ R ∈ Q.nodes, ∀ j ∈ DN.Menu.keys Z.item.d Z.item.k Hh,
      PieceModel A.box R.R.site (keyFun Z.item.F Hh gs a₁ j) bs Cw (u R) (ξ j) (qq j))
    (hqq : ∀ j i, 0 < qq j i ∧ qq j i ≤ Mq) (hMq : 100 ≤ Mq)
    (hC : 0 < Cw)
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
    (hbB : b = B p) {c : ℝ}
    (hc : c ≤ Q.prob (fun R => ∃ g : Orbit A.total Z.item.d Z.item.k,
      (R.Good ∧ DI.threshold (B p) ≤ Z.item.score Z.V (a₁ ∘ R.R.site) g) ∧ Mt R g)) :
    c - e / (DI.threshold bm / 8) ≤ Q.prob (Segment.represented
      (midList Z.item.F gs K₀ ⌊exp L⌋₊ (11*(12*Bd))
        (freqSet (DN.Menu.keys Z.item.d Z.item.k Hh) ξ)
        (fun t => Z.V.base (frontEquiv keep (Fin.natAdd (keptCount keep) t)))
        (Z.V.support.image fun y t => y (frontEquiv keep (Fin.natAdd (keptCount keep) t))))
      a₁) := by
  have hθ : 0 < DI.threshold bm / 8 := div_pos (exp_pos _) (by norm_num)
  refine (sub_le_sub_right hc _).trans (rule_keep Q hu0 hθ hu fun R hR hev hle => ?_)
  obtain ⟨g,⟨hG,hs⟩,hm⟩ := hev
  obtain ⟨q,⟨T₀⟩⟩ := hTop R g hm
  exact matched_sample Z R keep D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim hh hbm hnb htiny h8
    hHh hfro hbs ha (fun j hj => PieceModel.mono hC hle (hmod R hR j hj)) hqq hMq hC le_rfl
    hloss hLsT hcM hLs0 h₀ hr ρ hσ hn hR1 hR2 hR3 hR4 hH₁ hH₂ hcapN hdenN hH hbB hG hs

end DX
end FourTerm
