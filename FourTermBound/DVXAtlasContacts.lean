module

public import FourTermBound.DVXWindowInputs
public import FourTermBound.DVXCardBill
public import FourTermBound.DVContactInputs

@[expose] public section

/-!
# The final step, layer A: `SampleContacts` from conditions between numbers

Written by Claude (step C7 for `SampleContacts`).

`window_contacts` gives the conclusion of Astra's `Segment.contacts` for one
window of a chart, with every size as a hypothesis and with hypotheses on the
chart and the window. Here those hypotheses are discharged for the charts of
an atlas:

* the kept variables are the variables whose side is at least `exp τ`
  (`longAxis`); the first long variable of the chart carries the window of
  section two; the frozen variables are actual variables of the chart;
* the factor property of section two is `atlas_factors`, the partner models
  are `atlas_partners_sized` at the slice scale `bs` and the accuracy `g`;
* all counts of variables and dimensions are replaced by bounds through `B p`.

What is left is a list of conditions between the free scales (`FinalScales`)
and the numbers `B p`, `P p`, `E p`, `T p`, `budget p w`, `Menu.cost p w`,
`finalBudget p w` and `DS.leftPrice p w`: the structure `FinalSizes`.

* `chart_contacts`: one window of a chart, from `FinalSizes` and the two
  inputs (factors, partner models);
* `atlas_window`, `atlas_contacts`: the same for the sampling rule of an atlas;
  `Segment.contacts (S.draw call y)` for every centre `y`;
* `sized_contacts`: `S.Contacts call`;
* `sample_contacts_of_sizes`: `SampleContacts C δ`, if for every call there
  are scales with `FinalSizes`.

This file does not show that such scales exist. That is layer B.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

open DN DN.LiftLaw DP DT Cubes Cubes.Count DH
open DH.Offers DH.Catalogue DH.Cluster

/-- The free scales of the final step. -/
structure FinalScales where
  tau : ℝ
  bm : ℝ
  Lw : ℝ
  Bc : ℝ
  Cc : ℝ
  L2 : ℝ
  Bs : ℝ
  Ht : ℝ
  Bt : ℝ
  Lz : ℝ
  Bd : ℝ
  bx : ℝ
  Hh : ℝ
  rm : ℝ
  bs : ℝ
  g : ℝ
  Ls : ℝ
  Rg : ℝ
  H1 : ℝ
  H2 : ℝ
  c3 : ℝ
  LN : ℝ
  Nm : ℕ
  Mq : ℕ

/-- The conditions between the scales of the final step and the numbers of
the problem. No chart, window or sampling rule occurs in them. -/
structure FinalSizes (p : ℕ) (w : ℝ) (σ : FinalScales) : Prop where
  budget_bm : budget p w ≤ σ.bm
  bm_scale : σ.bm^10000 ≤ E p
  bm_big : (10:ℝ)^600 ≤ σ.bm
  tau_bm : 2 * σ.bm^7000000 ≤ σ.tau
  cut : 2 * exp (-(σ.bm^2/2)) ≤ Signal.cutoff (B p)
  Lw_bm : 2 * σ.bm^52500 ≤ σ.Lw
  long : exp σ.tau ≤ (T p:ℝ)
  win : 2 * exp (-(σ.bm^2/2)) < DI.threshold (B p)
  room_Lw : B p ≤ σ.Lw
  room_F : (σ.bm^35)^320 ≤ σ.Lw
  room_Bc : σ.Lw ≤ σ.Bc
  room_stacked : (7*(B p + (σ.bm^35)^320)+4)*(σ.Lw+σ.Lw) ≤ σ.Bc
  room_section : (12*B p+9)*σ.Lw ≤ σ.Bc
  room_edges : 8*σ.Bc + 1 ≤ σ.tau - B p
  room_slow : 9*σ.Bc ≤ σ.Cc
  room_rat : B p*(9*σ.Bc) ≤ σ.Cc
  Cc_big : 10 ≤ σ.Cc
  Cc_time : 20*(σ.Cc+1) ≤ P p - B p
  card : exp σ.Cc * (2*exp (-(3*(σ.Cc+1)))) <
    (DI.threshold (B p) - 2 * exp (-(σ.bm^2/2))) * exp (-(listCost (σ.bm^35))) / 2 *
      exp (-(B p*(B p + (σ.bm^35)^320)^2*(3*σ.Lw))) / 2
  step_Cc : B p ≤ σ.Cc + 1
  L2_Cc : 8*(σ.Cc+1) ≤ 7*σ.L2
  L2_count : 2 * B p * exp (B p + (B p^10 + B p)) ≤ exp σ.L2
  L2_dim : B p ≤ σ.L2
  L2_F : (σ.bm^35)^320 ≤ σ.L2
  Bs_one : σ.L2+(2*(σ.bm^35)^320*σ.L2+22*σ.L2) ≤ σ.Bs
  Bs_two : 4*(σ.bm^35)^320*σ.L2+(σ.bm^35)^320*(B p*(7*σ.L2)) ≤ σ.Bs
  Bs_Cc : σ.Cc ≤ σ.Bs
  Bs_edges : 6*σ.Bs + 1 ≤ σ.tau - B p
  Ht_Bs : 16*σ.Bs ≤ σ.Ht
  Ht_Cc : σ.Cc ≤ σ.Ht
  Bt_Ht : (4*B p+2)*σ.Ht ≤ σ.Bt
  low : σ.c3 ≤
    (DI.threshold (B p) - 2 * exp (-(σ.bm^2/2))) * exp (-(listCost (σ.bm^35))) / 2 *
      exp (-(B p*(B p + (σ.bm^35)^320)^2*(3*σ.Lw))) / 2
  Bt_big : B p ≤ σ.Bt
  Bt_ge : σ.Ht ≤ σ.Bt
  Lz_tau : σ.tau + 2 * B p + 1 ≤ σ.Lz
  Bd_eight : 8*(σ.Bt + σ.Lz) ≤ σ.Bd
  Bd_dim : B p + B p*(B p + 1) ≤ 12*σ.Bd
  menu : DN.Menu.Budget σ.bx σ.Hh σ.rm
  bx_big : B p ≤ σ.bx
  tiny : 100*(12*σ.Bd)*(1 + (B p + B p*(B p + 1))) + 1 ≤ σ.bx^5
  Hh_Bd : 8*σ.Bd ≤ σ.Hh
  bs_tau : σ.tau ≤ σ.bs
  bs_rm : B p + σ.rm ≤ σ.bs
  bs_big : 100 ≤ σ.bs
  g_nonneg : 0 ≤ σ.g
  g_bs : σ.g ≤ σ.bs
  bs_budget : budget p w^23 ≤ σ.bs
  kappa_scale : (budget p w^5*σ.bs)^100 ≤ E p
  kappa_time : B p*σ.bs + (budget p w^5*σ.bs)^60 + σ.g + 2 ≤ P p^7
  lists : exp (2*(budget p w^5*σ.bs)^60 + 3) ≤ σ.Nm
  moduli : exp ((budget p w^5*σ.bs)^60) ≤ σ.Mq
  moduli_big : 100 ≤ σ.Mq
  lists_le : (σ.Nm:ℝ) ≤ exp σ.LN
  LN_nonneg : 0 ≤ σ.LN
  loss : B p/σ.Mq + exp (2*(budget p w^5*σ.bs)^60 + 3) * (16 * B p / σ.Mq) ≤
    DI.threshold σ.bx/(16*exp (2*(budget p w^5*σ.bs)^60 + 3))
  Ls_loss : exp (-σ.Ls) ≤ DI.threshold σ.bx/(16*exp (2*(budget p w^5*σ.bs)^60 + 3))
  Ls_moduli : exp σ.rm * (σ.Mq:ℝ)^4 ≤ exp σ.Ls
  Ls_nonneg : 0 ≤ σ.Ls
  Bd_six : B p^5 ≤ 12*σ.Bd/2
  Ls_dim : B p ≤ σ.Ls
  Rg_Lz : σ.Lz ≤ σ.Rg
  Rg_Bt : σ.Bt ≤ σ.Rg
  Rg_three : σ.Bd + (11*(12*σ.Bd) +
    (2*(B p + B p*(B p + 1))*(11*(12*σ.Bd)) + (3*σ.Ls + σ.Lz + 1)) + 1) ≤ σ.Rg
  Rg_four : 2*σ.Bt + 2*σ.Lz ≤ σ.Rg
  H1_Rg : 8*(σ.Rg+1) ≤ σ.H1
  H2_H1 : 8*σ.H1 ≤ σ.H2
  cap : exp (2*B p + 1 + (4*(B p + B p*(B p + 1))*(11*(12*σ.Bd)) +
    (B p + B p*(B p + 1))*σ.Ls) + σ.Bt) ≤ DS.leftPrice p w
  den : 2*B p + 1 + (4*(B p + B p*(B p + 1))*(11*(12*σ.Bd)) +
    (B p + B p*(B p + 1))*σ.Ls) + σ.Bt ≤ Menu.cost p w
  H2_cost : σ.H2 ≤ Menu.cost p w
  count : σ.Bt + 1 + ((11*(12*σ.Bd) + 3) * ((B p + B p*(B p + 1)) * (B p + B p*(B p + 1))) +
    (B p + B p*(B p + 1)) +
    ((B p + B p*(B p + 1)) * (1 + 505*σ.Hh*σ.bx + σ.LN) + σ.tau * B p)) ≤ Menu.cost p w
  prob : exp (-(finalBudget p w)) ≤
    σ.c3 - exp (505*σ.Hh*σ.bx) * (4*exp (-σ.g)) / (DI.threshold σ.bx / 8)

variable {p d C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

section chart
variable {A : Chart p w U}

/-- One window of a chart: the conclusion of `Segment.contacts`, from the
conditions between numbers, the factor property of section two for the
variables kept by the length of their side, and the partner models. -/
theorem chart_contacts (H : LiftLaw A) (call : Call p C δ w t I f U) (Z : Window A)
    {σ : FinalScales} (h : FinalSizes p w σ) {a : Pt I.n → ℝ}
    (ha : ∀ i ∈ I.sites, |a i| ≤ 1)
    (hW : WindowFactors (H.law call) σ.bm (Signal.cutoff (B p)) σ.Lw (longAxis A σ.tau)
      (clampOne a))
    {Cw : ℝ} (hC : 0 < Cw) (hCb : Cw ≤ exp (2*(budget p w^5*σ.bs)^60 + 3))
    (hpart : ∀ gs : Orbit I.n Z.item.d Z.item.k,
      ∃ (NN : DN.Menu.Key Z.item.d Z.item.k → ℕ) (ξ : ∀ j, Fin (NN j) → Fin I.n → ℝ)
        (qq : ∀ j, Fin (NN j) → ℕ) (u : Drawn A → ℝ),
        (∀ j, NN j ≤ σ.Nm) ∧ (∀ j i, 0 < qq j i ∧ qq j i ≤ σ.Mq) ∧
        (∀ R ∈ (H.law call).nodes, 0 ≤ u R) ∧
        (H.law call).apply u ≤
          ((DN.Menu.keys Z.item.d Z.item.k σ.Hh).card:ℝ) * (4*exp (-σ.g)) ∧
        ∀ R ∈ (H.law call).nodes, ∀ j ∈ DN.Menu.keys Z.item.d Z.item.k σ.Hh,
          PieceModel A.box R.R.site (keyFun Z.item.F σ.Hh gs (clampOne a) j) σ.bs Cw (u R)
            (ξ j) (qq j))
    (hwin : DI.threshold (B p) ≤ (H.law call).prob (winning Z a)) :
    ∃ Y : Finset (Segment.SiteMaps Z), (Y.card:ℝ) ≤ exp (Menu.cost p w) ∧
      exp (-(finalBudget p w)) ≤ (H.law call).prob (Segment.represented Y a) := by
  have hb : 100 ≤ B p := A.big
  have hb0 : 0 ≤ B p := by linarith only [hb]
  have hBb : B p ≤ σ.bm := (budget_ge p w).trans h.budget_bm
  have htot : (A.total:ℝ) ≤ B p := A.parameters.dim call
  have hbm0 : 0 ≤ σ.bm := hb0.trans hBb
  have hτ0 : 0 ≤ σ.tau := by
    have h7 := pow_nonneg hbm0 7000000
    linarith only [h.tau_bm,h7]
  have hF0 : 0 ≤ (σ.bm^35)^320 := pow_nonneg (pow_nonneg hbm0 35) 320
  have hLw0 : 0 ≤ σ.Lw := hb0.trans h.room_Lw
  have hCc0 : 0 ≤ σ.Cc := by linarith only [h.Cc_big]
  have hL20 : 0 ≤ σ.L2 := hb0.trans h.L2_dim
  have hBs0 : 0 ≤ σ.Bs := hCc0.trans h.Bs_Cc
  have hHt0 : 0 ≤ σ.Ht := hCc0.trans h.Ht_Cc
  have hBt0 : 0 ≤ σ.Bt := hb0.trans h.Bt_big
  have hLz0 : 0 ≤ σ.Lz := by linarith only [h.Lz_tau,hτ0,hb0]
  have hBd0 : 0 ≤ σ.Bd := by linarith only [h.Bd_eight,hBt0,hLz0]
  have hbx0 : 0 ≤ σ.bx := hb0.trans h.bx_big
  have hHh0 : 0 ≤ σ.Hh := (pow_nonneg hbx0 5).trans h.menu.high
  have hP : 1000 ≤ P p := call.high_P
  have hθx : 0 < DI.threshold σ.bx := exp_pos _
  have hMq0 : (0:ℝ) < σ.Mq := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) h.moduli_big)
  obtain ⟨j₀,hj₀⟩ := firstLong_front A h.long
  obtain ⟨ρ,hρ⟩ := frozen_choice A h.long
  obtain ⟨D⟩ := window_expansion Z
  have hDn := window_dim call Z (longAxis A σ.tau)
  have hkept := kept_le A call (longAxis A σ.tau)
  have hfroz := frozen_le A call (longAxis A σ.tau)
  have hIn : (I.n:ℝ) ≤ B p := (Nat.cast_le.mpr (site_le_total A)).trans htot
  have hgain : 0 ≤ DI.threshold (B p) - 2 * exp (-(σ.bm^2/2)) := (sub_pos.mpr h.win).le
  have hkeys := DN.Menu.key_bound h.menu (Z.data.horiz.trans h.bx_big)
    (Z.data.central.trans h.bx_big)
  obtain ⟨Y,hY,hp⟩ := window_contacts H call Z (longAxis A σ.tau) ha D hW h.bm_big hb0 hBb
    h.Lw_bm (data_raise Z.data hBb) h.win hwin
    (Bc := σ.Bc) (Cc := σ.Cc)
    (fun f' hf' => head_room Z f' hf' h.room_Lw h.room_F h.room_Bc h.room_stacked
      h.room_section h.room_edges h.room_slow h.room_rat)
    j₀ (N := Z.V.len (firstLong A)) (L₂ := σ.L2) (Bs := σ.Bs) (Ht := σ.Ht) (Bt := σ.Bt)
    (bb := P p) (c₂ := 2*exp (-(3*(σ.Cc+1)))) (lam := B p) (ν := B p^10 + B p)
    h.Cc_big (firstLong_pos Z) (h.Cc_time.trans (firstLong_log_ge Z))
    (firstLong_edge Z (longAxis A σ.tau) j₀ hj₀)
    (fun l => by rw [hj₀]; exact firstLong_room call Z l)
    (by linarith only [hP]) (firstLong_log_le Z)
    (section_two_size hP (by linarith only [h.Cc_time,h.Cc_big,hb0]))
    (fun f' hf' => lt_of_lt_of_le h.card
      (gain_mono hgain (price_le Z.data.horiz Z.data.central hf' hLw0)))
    ((head_step Z (longAxis A σ.tau)).trans (exp_monotone h.step_Cc))
    h.L2_Cc
    (by rw [hj₀,firstLong_side,mul_comm]; exact firstLong_len_ge Z)
    (by rw [hj₀]; exact firstLong_noise A call)
    (le_trans (mul_le_mul_of_nonneg_right (by linarith only [hkept]) (exp_pos _).le)
      h.L2_count)
    (hIn.trans h.L2_dim) h.L2_F h.Bs_one
    (by
      have h1 : (I.n:ℝ)*(7*σ.L2) ≤ B p*(7*σ.L2) :=
        mul_le_mul_of_nonneg_right hIn (by linarith only [hL20])
      have h2 := mul_le_mul_of_nonneg_left h1 hF0
      linarith only [h2,h.Bs_two])
    h.Bs_Cc
    (fun i => kept_edge_lt Z (by linarith only [hBs0]) h.Bs_edges i)
    h.Ht_Bs h.Ht_Cc
    ((mul_le_mul_of_nonneg_right (by linarith only [Z.data.central]) hHt0).trans h.Bt_Ht)
    (c₃ := σ.c3)
    (fun f' hf' => h.low.trans
      (gain_mono hgain (price_le Z.data.horiz Z.data.central hf' hLw0)))
    hb Z.data h.Bt_big h.Bt_ge
    (Bd := σ.Bd) (Lz := σ.Lz)
    (frozen_span Z (hfroz.trans (by linarith only [add_one_le_exp (B p)]))
      (by linarith only [hτ0,hb0]) h.Lz_tau)
    (by linarith only [h.Bd_eight,hBt0,hLz0])
    (by linarith only [h.Bd_eight,h.Bt_big,hb,hLz0])
    (by linarith only [h.Bd_eight,h.Bt_big,hb,hLz0])
    (hDn.trans h.Bd_dim)
    (Hh := σ.Hh) (bx := σ.bx) (rm := σ.rm) (bs := σ.bs) (Cw := Cw) (Ls := σ.Ls) (Mq := σ.Mq)
    h.menu h.bx_big (hkept.trans h.bx_big) (tiny_bound hBd0 hDn h.tiny) h.Bd_eight h.Hh_Bd
    (fun s => (frozen_side A s).le.trans (exp_monotone h.bs_tau)) h.bs_rm
    (Nm := σ.Nm) hpart h.moduli_big hC
    (loss_mono (Nat.cast_nonneg _) htot hC hCb hMq0 hθx.le h.loss)
    (h.Ls_loss.trans (div_mono_den hθx.le hC hCb))
    h.Ls_moduli h.Ls_nonneg
    (by unfold DI.threshold; exact exp_monotone (neg_le_neg h.Bd_six))
    ρ hρ (Rg := σ.Rg) (H₁ := σ.H1) (H₂ := σ.H2)
    (hkept.trans h.Ls_dim) h.Rg_Lz h.Rg_Bt (dim_three hDn hBd0 h.Rg_three) h.Rg_four
    h.H1_Rg h.H2_H1
    (le_trans (exp_monotone (dim_den hDn hBd0 h.Ls_nonneg)) h.cap)
    (le_trans (dim_den hDn hBd0 h.Ls_nonneg) h.den) h.H2_cost
  refine ⟨Y,?_,?_⟩
  · have hcard := card_bill hBt0 (by linarith only [hBd0] : 0 ≤ 11*(12*σ.Bd)) hDn hkeys
      (mul_nonneg (mul_nonneg (by norm_num) hHh0) hbx0) h.lists_le h.LN_nonneg
      (frozen_prod call Z hτ0)
    exact ((Nat.cast_le.mpr hY).trans hcard).trans (exp_monotone h.count)
  · refine le_trans (h.prob.trans ?_) hp
    have h4 : ((DN.Menu.keys Z.item.d Z.item.k σ.Hh).card:ℝ) * (4*exp (-σ.g)) ≤
        exp (505*σ.Hh*σ.bx) * (4*exp (-σ.g)) :=
      mul_le_mul_of_nonneg_right hkeys (by
        have hg := exp_pos (-σ.g)
        linarith only [hg])
    have hθ8 : 0 ≤ DI.threshold σ.bx / 8 := div_nonneg hθx.le (by norm_num)
    exact sub_le_sub_left (div_le_div_of_nonneg_right h4 hθ8) σ.c3

end chart

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- One window of a chart of an atlas, under its sampling rule. -/
theorem atlas_window {σ : FinalScales} (h : FinalSizes p w σ)
    (Z : Window ((S.actualDensities call).atlas y)) {a : Pt I.n → ℝ}
    (ha : ∀ i ∈ I.sites, |a i| ≤ 1)
    (hwin : DI.threshold (B p) ≤ (S.draw call y).prob (winning Z a)) :
    ∃ Y : Finset (Segment.SiteMaps Z), (Y.card:ℝ) ≤ exp (Menu.cost p w) ∧
      exp (-(finalBudget p w)) ≤ (S.draw call y).prob (Segment.represented Y a) := by
  have hb : 100 ≤ B p := ((S.actualDensities call).atlas y).big
  have hβ : 100 ≤ budget p w := hb.trans (budget_ge p w)
  have hβ0 : 0 ≤ budget p w := by linarith only [hβ]
  have htot : ((((S.actualDensities call).atlas y).total : ℕ) : ℝ) ≤ B p :=
    ((S.actualDensities call).atlas y).parameters.dim call
  have hs0 : 0 ≤ σ.bs := by linarith only [h.bs_big]
  have hκ0 := partnerScale_nonneg (n := ((S.actualDensities call).atlas y).total) hs0
    h.g_nonneg hβ0
  have hκ : partnerScale ((S.actualDensities call).atlas y).total σ.bs σ.g (budget p w) ≤
      budget p w^5*σ.bs :=
    partnerScale_le hβ (htot.trans (budget_ge p w)) (by linarith only [h.bs_big]) h.g_nonneg
      h.g_bs h.bs_budget
  have hκ60 := pow_le_pow_left₀ hκ0 hκ 60
  have hκ100 := pow_le_pow_left₀ hκ0 hκ 100
  have hts : ((((S.actualDensities call).atlas y).total : ℕ) : ℝ)*σ.bs ≤ B p*σ.bs :=
    mul_le_mul_of_nonneg_right htot hs0
  have hCb : exp (2*(partnerScale ((S.actualDensities call).atlas y).total σ.bs σ.g
      (budget p w))^60 + 3) ≤ exp (2*(budget p w^5*σ.bs)^60 + 3) :=
    exp_monotone (by linarith only [hκ60])
  exact chart_contacts (A := (S.actualDensities call).atlas y) (S.precise call y) call Z h ha
    (atlas_factors S call y h.budget_bm h.bm_scale h.bm_big h.tau_bm h.cut h.Lw_bm
      (fun _ hj => hj) a)
    (exp_pos _) hCb
    (atlas_partners_sized S call y h.bs_big h.g_nonneg (hκ100.trans h.kappa_scale)
      (by linarith only [hts,hκ60,h.kappa_time]) (hCb.trans h.lists)
      ((exp_monotone hκ60).trans h.moduli) Z.item.F σ.Hh a)
    hwin

/-- Astra's `Segment.contacts` for the sampling rule of an atlas at every
centre, from the conditions between numbers. -/
theorem atlas_contacts {σ : FinalScales} (h : FinalSizes p w σ) :
    Segment.contacts (S.draw call y) :=
  fun Z _ ha _ _ hwin => atlas_window S call y h Z ha hwin

/-- Astra's `Atlas.Contacts`, from the conditions between numbers. -/
theorem sized_contacts {σ : FinalScales} (h : FinalSizes p w σ) : S.Contacts call := by
  unfold Atlas.Contacts
  exact Filter.Eventually.of_forall fun y => atlas_contacts S call y h

end atlas

/-- `SampleContacts`, if for every call there are scales that satisfy the
conditions between numbers. -/
theorem sample_contacts_of_sizes {C₀ : ℕ} {δ₀ : ℝ}
    (h : ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
      Call p C₀ δ₀ w t I f U → ∃ σ : FinalScales, FinalSizes p w σ) :
    SampleContacts C₀ δ₀ := by
  intro p w t I f d U call
  obtain ⟨σ,hσ⟩ := h p w t I f d U call
  exact sized_contacts _ call hσ

end DX
end FourTerm
