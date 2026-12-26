module

public import FourTermBound.DVXWindowChain
public import FourTermBound.DVXMatchedContacts
public import FourTermBound.DVXClamp
public import FourTermBound.DVXListCount

@[expose] public section

/-!
# The contact statement for one window, with every size as a hypothesis

Written by Claude (step C7 for `SampleContacts`, the assembly, second layer).
`window_contacts`, for a chart, a lift law on it, a window `Z` and a function
`a` that is bounded by one on the sites: if the winning samples have weight
at least the threshold, then there is a list `Y` of middle maps with

* an explicit bound for its size (the product of the sizes of the four
  ranges of `midList`), and
* weight at least `c₃ - e / (threshold bx / 8)` for the samples that are
  represented by `Y` in the sense of Astra's definition.

This is the conclusion of `Segment.contacts` for the window, except that the
two numbers are not yet compared with `exp (Menu.cost p w)` and with
`exp (-(finalBudget p w))`. It joins `window_top` (section 2),
`matched_contacts` (sections 3 and 4 and the raw form) and the count of the
list. The function is cut off at absolute value one first (`clampOne`), and
the result is transferred back at the end. Hypotheses: the factor property
of section 2 for the cut-off function (`hW`), the partner models of all keys
for every fixed orbit (`hpart`), and every numerical condition.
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
open DN DN.LiftLaw DP DT Cubes Cubes.Count DH
open DH.Offers DH.Catalogue DH.Cluster

variable {p d C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

section chart
variable {A : Chart p w U}

/-- The contact statement for one window, with every size as a hypothesis. -/
theorem window_contacts (H : LiftLaw A) (call : Call p C δ w t I f U) (Z : Window A)
    (keep : Fin A.total → Prop) {a : Pt I.n → ℝ} (ha : ∀ i ∈ I.sites, |a i| ≤ 1)
    {bm Lw : ℝ} (D : DJ.Expansion Z.item.F ((B p)^2))
    (hW : WindowFactors (H.law call) bm (Signal.cutoff (B p)) Lw keep (clampOne a))
    (hbm : (10:ℝ)^600 ≤ bm) (hB0 : 0 ≤ B p) (hBb : B p ≤ bm)
    (hLw : 2 * bm^52500 ≤ Lw) (hF : Data Z.item.F bm)
    (hc : 2 * exp (-(bm^2/2)) < DI.threshold (B p))
    (hwin : DI.threshold (B p) ≤ (H.law call).prob (winning Z a))
    {Bc Cc : ℝ}
    (hr : ∀ f' : ℕ, (f':ℝ) ≤ (bm^35)^320 →
      DH.Pairs.Room (Groups.head (restrict Z.V (frontEquiv keep))).box Z.item.d Z.item.k f'
        Lw Bc Cc)
    (j₀ : Fin (keptCount keep)) {N : ℕ} {L₂ Bs Ht Bt bb c₂ lam ν : ℝ}
    (hCc : 10 ≤ Cc) (hN : 0 < N) (hn : 20*(Cc+1) ≤ log N)
    (hj : (N:ℝ) ≤ 4*DH.edge (Groups.head (restrict Z.V (frontEquiv keep))).box j₀)
    (hu : ∀ l : Fin I.n, N ≤
      ⌊A.half false (some (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀))) /
        A.pitch l (some (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀)))⌋₊)
    (hB : 100 ≤ bb) (hNb : log N ≤ bb)
    (hsize : exp (-(3*(Cc+1))) + 2*exp (-bb) + exp (14*bb*bb) * exp (-(P p^7)) < c₂)
    (hcard : ∀ f' : ℕ, (f':ℝ) ≤ (bm^35)^320 → exp Cc * c₂ <
      (DI.threshold (B p) - 2 * exp (-(bm^2/2))) * exp (-(listCost (bm^35))) / 2 *
        exp (-(price Z.item.d f' Z.item.k Lw)) / 2)
    (hstep : ((Groups.head (restrict Z.V (frontEquiv keep))).step:ℝ) ≤ exp (Cc+1))
    (hL₂ : 8*(Cc+1) ≤ 7*L₂)
    (hNl : exp (-lam) *
      (A.sides (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀)) : ℝ) ≤ N)
    (hν : exp (-ν) ≤
      A.half false (some (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀))))
    (hc₀ : 2 * (keptCount keep:ℝ) * exp (lam + ν) ≤ exp L₂)
    (hnL : (I.n:ℝ) ≤ L₂) (hfL : (bm^35)^320 ≤ L₂)
    (he : L₂+(2*(bm^35)^320*L₂+22*L₂) ≤ Bs)
    (hr₂ : 4*(bm^35)^320*L₂+(bm^35)^320*(I.n*(7*L₂)) ≤ Bs)
    (hBs : Cc ≤ Bs)
    (hedge : ∀ i, exp (6*Bs) < DH.edge (Groups.head (restrict Z.V (frontEquiv keep))).box i)
    (hHt : 16*Bs ≤ Ht) (hCH : Cc ≤ Ht) (hBt : (4*(Z.item.k:ℝ)+2)*Ht ≤ Bt)
    {c₃ : ℝ}
    (hlow : ∀ f' : ℕ, (f':ℝ) ≤ (bm^35)^320 → c₃ ≤
      (DI.threshold (B p) - 2 * exp (-(bm^2/2))) * exp (-(listCost (bm^35))) / 2 *
        exp (-(price Z.item.d f' Z.item.k Lw)) / 2)
    (hb100 : 100 ≤ B p) (hfB : Data Z.item.F (B p)) (hl : B p ≤ Bt) (hHB : Ht ≤ Bt)
    {Bd Lz : ℝ}
    (hz : 1 + ∑ t : Fin (frozenCount keep),
      (Z.V.step:ℝ) * Z.V.len (frontEquiv keep (Fin.natAdd (keptCount keep) t)) ≤ exp Lz)
    (hL : 2*Bt + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : Bt + 1 ≤ Bd)
    (hdim : ((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ) ≤ 12*Bd)
    {Hh bx rm bs Cw Ls : ℝ} {Mq : ℕ}
    (hh : DN.Menu.Budget bx Hh rm) (hbx : B p ≤ bx) (hnb : (keptCount keep:ℝ) ≤ bx)
    (htiny : DI.threshold bx ≤
      Signal.tiny (12*Bd) (Z.item.d + Z.item.k * (frozenCount keep + 1))/2)
    (h8 : 8*(Bt + Lz) ≤ Bd) (hHh : 8*Bd ≤ Hh)
    (hfro : ∀ t : Fin (frozenCount keep),
      (A.sides (frontEquiv keep (Fin.natAdd (keptCount keep) t)) : ℝ) ≤ exp bs)
    (hbs : B p + rm ≤ bs)
    {Nm : ℕ} {e : ℝ}
    (hpart : ∀ gs : Orbit I.n Z.item.d Z.item.k,
      ∃ (NN : DN.Menu.Key Z.item.d Z.item.k → ℕ) (ξ : ∀ j, Fin (NN j) → Fin I.n → ℝ)
        (qq : ∀ j, Fin (NN j) → ℕ) (u : Drawn A → ℝ),
        (∀ j, NN j ≤ Nm) ∧ (∀ j i, 0 < qq j i ∧ qq j i ≤ Mq) ∧
        (∀ R ∈ (H.law call).nodes, 0 ≤ u R) ∧ (H.law call).apply u ≤ e ∧
        ∀ R ∈ (H.law call).nodes, ∀ j ∈ DN.Menu.keys Z.item.d Z.item.k Hh,
          PieceModel A.box R.R.site (keyFun Z.item.F Hh gs (clampOne a) j) bs Cw (u R)
            (ξ j) (qq j))
    (hMq : 100 ≤ Mq) (hC : 0 < Cw)
    (hloss : (A.total:ℝ)/Mq + Cw * (16 * A.total / Mq) ≤ DI.threshold bx/(16*Cw))
    (hLsT : exp (-Ls) ≤ DI.threshold bx/(16*Cw)) (hcM : exp rm * (Mq:ℝ)^4 ≤ exp Ls)
    (hLs0 : 0 ≤ Ls)
    (hr6 : exp (-(12*Bd/2)) ≤ DI.threshold (B p))
    (ρ : Fin (frozenCount keep) → Fin (A.large.n + A.small.n))
    (hσ : ∀ t, frontEquiv keep (Fin.natAdd (keptCount keep) t) =
      Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ t))
    {Rg H₁ H₂ : ℝ} (hn6 : (keptCount keep:ℝ) ≤ Ls) (hR1 : Lz ≤ Rg) (hR2 : Bt ≤ Rg)
    (hR3 : Bd + (11*(12*Bd) +
      (2*((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ)*(11*(12*Bd)) +
      (3*Ls + Lz + 1)) + 1) ≤ Rg)
    (hR4 : 2*Bt + 2*Lz ≤ Rg) (hH₁ : 8*(Rg+1) ≤ H₁) (hH₂ : 8*H₁ ≤ H₂)
    (hcapN : exp (2*B p + 1 +
      (4*((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ)*(11*(12*Bd)) +
      ((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ)*Ls) + Bt) ≤
        DS.leftPrice p w)
    (hdenN : 2*B p + 1 +
      (4*((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ)*(11*(12*Bd)) +
      ((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ)*Ls) + Bt ≤ Menu.cost p w)
    (hH : H₂ ≤ Menu.cost p w) :
    ∃ Y : Finset (Segment.SiteMaps Z),
      Y.card ≤ (⌊exp Bt⌋₊ + 1) *
        ((2 * ⌈exp (11*(12*Bd))⌉₊ + 1) ^
            ((Z.item.d + Z.item.k * (frozenCount keep + 1)) *
              (Z.item.d + Z.item.k * (frozenCount keep + 1))) *
          2 ^ (Z.item.d + Z.item.k * (frozenCount keep + 1)) *
          ((1 + (DN.Menu.keys Z.item.d Z.item.k Hh).card * Nm) ^
              (Z.item.d + Z.item.k * (frozenCount keep + 1)) *
            ∏ t : Fin (frozenCount keep),
              Z.V.len (frontEquiv keep (Fin.natAdd (keptCount keep) t)))) ∧
      c₃ - e / (DI.threshold bx / 8) ≤ (H.law call).prob (Segment.represented Y a) := by
  have hp : DI.threshold (B p) ≤ (H.law call).prob (fun R =>
      ∃ g : Orbit A.total Z.item.d Z.item.k, R.Good ∧
        DI.threshold (B p) ≤ Z.item.score Z.V (clampOne a ∘ R.R.site) g) :=
    hwin.trans (Rule.prob_mono fun R _ hw => by
      obtain ⟨hg,g,hs⟩ := winning_clamp ha hw
      exact ⟨g,hg,hs⟩)
  obtain ⟨f',Q',gs,K₀,hf',h0,hK,hprob,hT⟩ := window_top H call Z keep D hW hbm hB0 hBb hBb
    hLw hF (fun R g => R.Good ∧
      DI.threshold (B p) ≤ Z.item.score Z.V (clampOne a ∘ R.R.site) g)
    hc hp hr j₀ hCc hN hn hj hu hB hNb hsize hcard hstep hL₂ hNl hν hc₀ hnL hfL he hr₂ hBs
    hedge hHt hCH hBt
  obtain ⟨NN,ξ,qq,u,hNN,hqq,hu0,hue,hmod⟩ := hpart gs
  refine ⟨midList Z.item.F gs K₀ ⌊exp Bt⌋₊ (11*(12*Bd))
    (freqSet (DN.Menu.keys Z.item.d Z.item.k Hh) ξ)
    (fun t => Z.V.base (frontEquiv keep (Fin.natAdd (keptCount keep) t)))
    (Z.V.support.image fun y t => y (frontEquiv keep (Fin.natAdd (keptCount keep) t))),
    ?_,?_⟩
  · have hsum : ∑ key ∈ DN.Menu.keys Z.item.d Z.item.k Hh, NN key ≤
        (DN.Menu.keys Z.item.d Z.item.k Hh).card * Nm := by
      have h := Finset.sum_le_card_nsmul (DN.Menu.keys Z.item.d Z.item.k Hh) NN Nm
        (fun j _ => hNN j)
      rwa [smul_eq_mul] at h
    have hXi : (freqSet (DN.Menu.keys Z.item.d Z.item.k Hh) ξ).card ≤
        1 + (DN.Menu.keys Z.item.d Z.item.k Hh).card * Nm :=
      (freqSet_card _ ξ).trans (Nat.add_le_add_left hsum 1)
    exact (midList_card _ _ _ _ _ _ _ _).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (good_frames_card _ _) (Nat.mul_le_mul (Nat.pow_le_pow_left hXi _)
        (labels_card Z.V (fun t => frontEquiv keep (Fin.natAdd (keptCount keep) t))))))
  · have hmc := matched_contacts (H.law call) Z keep D (clampOne a)
      (fun R g => WinMatched A Lw keep (clampOne a) Z.V D Q' R g) hT hb100 hfB hl
      (hK.raise hHB) hz hL hLz hL1 hdim hh hbx hnb htiny h8 hHh hfro hbs (clampOne_abs a) hu0
      hue hmod hqq hMq hC hloss hLsT hcM hLs0 h0 hr6 ρ hσ hn6 hR1 hR2 hR3 hR4 hH₁ hH₂ hcapN
      hdenN hH rfl ((hlow f' hf').trans hprob.le)
    exact hmc.trans (Rule.prob_mono fun R _ h => represented_unclamp ha h)

end chart

end DX
end FourTerm
