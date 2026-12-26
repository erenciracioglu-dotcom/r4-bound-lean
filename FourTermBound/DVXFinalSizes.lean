module

public import FourTermBound.DVXChoiceFields

@[expose] public section

/-!
# The final step, layer B: the chosen scales satisfy the final sizes

Written by Claude (step C7 for `SampleContacts`).

* `final_sizes`: for `100 ≤ B p`, the late condition
  `returnScale (budget p w) ^ (10^13) ≤ E p` and `E p ^ 2 ≤ P p`, the scales
  `finalChoice (budget p w) (B p)` satisfy every condition of `FinalSizes p w`.
  The conditions without `E p`, `P p`, `T p` and the budgets are in
  `DVXChoiceFields`; the others are comparisons of powers of the budget, with
  exponents computed by the calculus of `DVXPowers`:
  the largest exponent that is compared with `Menu.cost p w`
  (the budget to the power `8100000000000`) is below `3780504004000`.
* `sample_contacts`: Astra's statement `SampleContacts C δ`, for every `C` and
  `δ`, by `sample_contacts_of_sizes`; a call provides the three hypotheses of
  `final_sizes`.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

open DN DN.LiftLaw DP DT Cubes Cubes.Count DH

/-- The chosen scales satisfy the conditions of the final step. -/
theorem final_sizes {p : ℕ} {w : ℝ} (hb : 100 ≤ B p)
    (hds : returnScale (budget p w) ^ (10^13:ℕ) ≤ E p) (hsize : E p ^ 2 ≤ P p) :
    FinalSizes p w (finalChoice (budget p w) (B p)) := by
  have h : Base (budget p w) (B p) := ⟨hb.trans (budget_ge p w),hb,budget_ge p w⟩
  have hβ := h.big
  have hb0 := h.b0
  have hbb : Pw (budget p w) 1 (B p) := Pw.of_le hb0 h.le
  have hβ1 : (1:ℝ) ≤ budget p w := by linarith only [hβ]
  have hE : budget p w^(10^6*10^13) ≤ E p := by
    unfold returnScale at hds
    rwa [← pow_mul] at hds
  have hE1 : 1 ≤ E p := (one_le_pow₀ hβ1).trans hE
  have hEP : E p ≤ P p := (le_self_pow₀ hE1 (by norm_num)).trans hsize
  have hP1 : 1 ≤ P p := hE1.trans hEP
  have hT : exp (E p^3) ≤ (T p:ℝ) := by
    rw [T]
    exact Nat.le_ceil _
  have toE : ∀ {x : ℝ} {k : ℕ}, Pw (budget p w) k x → k ≤ 10^6*10^13 → x ≤ E p :=
    fun hx hk => (hx.mono hβ hk).le.trans hE
  have hcost : Menu.cost p w = budget p w^(10^6*8100000) := by
    unfold Menu.cost returnScale
    rw [← pow_mul]
  have hfB : finalBudget p w = budget p w^(10^6*9000000) := by
    unfold finalBudget returnScale
    rw [← pow_mul]
  have hBt := cBt_pw hβ hb0 h.le
  have hBd := cBd_pw hβ hb0 h.le
  have hLs := cLs_pw hβ hb0 h.le
  have hSl := cSl_pw hβ hb0 h.le
  have hKap := cKap_pw hβ hb0 h.le
  have hG := cG_pw hβ hb0 h.le
  have hHh := cHh_pw hβ hb0 h.le
  have hBx : Pw (budget p w) 10501400006 (cBx (budget p w)) := cBx_pw hβ
  have hLc := cLc_pw hβ hb0 h.le
  have hTau := cTau_pw hβ hb0 h.le
  have hW := cW_pw hβ hb0 h.le
  have hDm : Pw (budget p w) 4 (B p + B p*(B p + 1)) := by
    have hDm' := cDm_pw hβ hb0 h.le
    rw [cDm] at hDm'
    exact hDm'
  have hCc := cCc_pw hβ hb0 h.le
  have hRg := cRg_pw hβ hb0 h.le
  have hCt : 20*(cCc (budget p w) (B p) + 1) + B p ≤ E p :=
    toE (((Pw.n1 hβ).mul (hCc.add hβ (Pw.n1 hβ))).add hβ hbb) (by decide)
  have hKt : B p*cSl (budget p w) (B p) + (cKap (budget p w) (B p))^60 +
      cG (budget p w) (B p) + 2 ≤ E p :=
    toE ((((hbb.mul hSl).add hβ (hKap.pow 60)).add hβ hG).add hβ (Pw.n1 hβ)) (by decide)
  have hX : 2*B p + 1 + (4*(B p + B p*(B p + 1))*(11*(12*cBd (budget p w) (B p))) +
      (B p + B p*(B p + 1))*cLs (budget p w) (B p)) + cBt (budget p w) (B p) ≤
      budget p w^(10^6*8100000) :=
    ((((((Pw.n1 hβ).mul hbb).add hβ (Pw.n1 hβ)).add hβ
      ((((Pw.n1 hβ).mul hDm).mul ((Pw.n1 hβ).mul ((Pw.n1 hβ).mul hBd))).add hβ
        (hDm.mul hLs))).add hβ hBt).mono hβ (by decide)).le
  have hH2 : 8*(8*(cRg (budget p w) (B p) + 1)) ≤ budget p w^(10^6*8100000) :=
    (((Pw.n1 hβ).mul ((Pw.n1 hβ).mul (hRg.add hβ (Pw.n1 hβ)))).mono hβ (by decide)).le
  have hA : Pw (budget p w) 52507000040
      ((11*(12*cBd (budget p w) (B p)) + 3) *
        ((B p + B p*(B p + 1)) * (B p + B p*(B p + 1)))) :=
    ((((Pw.n1 hβ).mul ((Pw.n1 hβ).mul hBd)).add hβ (Pw.n1 hβ)).mul (hDm.mul hDm)).mono hβ
      (by decide)
  have hQ : Pw (budget p w) 3780504003920
      ((B p + B p*(B p + 1)) * (1 + 505*cHh (budget p w) (B p)*cBx (budget p w) +
        (cLc (budget p w) (B p) + 1))) :=
    (hDm.mul (((Pw.n1 hβ).add hβ (((Pw.n2 hβ).mul hHh).mul hBx)).add hβ
      (hLc.add hβ (Pw.n1 hβ)))).mono hβ (by decide)
  have hcount : cBt (budget p w) (B p) + 1 +
      ((11*(12*cBd (budget p w) (B p)) + 3) *
        ((B p + B p*(B p + 1)) * (B p + B p*(B p + 1))) +
      (B p + B p*(B p + 1)) +
      ((B p + B p*(B p + 1)) * (1 + 505*cHh (budget p w) (B p)*cBx (budget p w) +
        (cLc (budget p w) (B p) + 1)) + cTau (budget p w) (B p) * B p)) ≤
      budget p w^(10^6*8100000) :=
    (((hBt.add hβ (Pw.n1 hβ)).add hβ
      ((hA.add hβ hDm).add hβ (hQ.add hβ (hTau.mul hbb)))).mono hβ (by decide)).le
  have hWf : cW (budget p w) (B p) + 16 ≤ finalBudget p w :=
    ((hW.add hβ (Pw.n1 hβ)).mono hβ (by decide)).le.trans (le_of_eq hfB.symm)
  exact
    { budget_bm := fc_budget_bm h
      bm_scale := toE ((cBm_pw hβ).pow 10000) (by decide)
      bm_big := fc_bm_big h
      tau_bm := fc_tau_bm h
      cut := fc_cut h
      Lw_bm := fc_Lw_bm h
      long := (exp_monotone ((toE hTau (by decide)).trans
        (le_self_pow₀ hE1 (by norm_num)))).trans hT
      win := fc_win h
      room_Lw := fc_room_Lw h
      room_F := fc_room_F h
      room_Bc := fc_room_Bc h
      room_stacked := fc_room_stacked h
      room_section := fc_room_section h
      room_edges := fc_room_edges h
      room_slow := fc_room_slow h
      room_rat := fc_room_rat h
      Cc_big := le_trans (by norm_num) (fc_Cc_big h)
      Cc_time := by
        show 20*(cCc (budget p w) (B p) + 1) ≤ P p - B p
        linarith only [hCt,hEP]
      card := fc_card h
      step_Cc := fc_step_Cc h
      L2_Cc := fc_L2_Cc h
      L2_count := fc_L2_count h
      L2_dim := fc_L2_dim h
      L2_F := fc_L2_F h
      Bs_one := fc_Bs_one h
      Bs_two := fc_Bs_two h
      Bs_Cc := fc_Bs_Cc h
      Bs_edges := fc_Bs_edges h
      Ht_Bs := fc_Ht_Bs h
      Ht_Cc := fc_Ht_Cc h
      Bt_Ht := fc_Bt_Ht h
      low := le_refl _
      Bt_big := fc_Bt_big h
      Bt_ge := fc_Bt_ge h
      Lz_tau := fc_Lz_tau _ _
      Bd_eight := fc_Bd_eight h
      Bd_dim := fc_Bd_dim h
      menu := fc_menu h
      bx_big := fc_bx_big h
      tiny := fc_tiny h
      Hh_Bd := fc_Hh_Bd h
      bs_tau := fc_bs_tau h
      bs_rm := fc_bs_rm h
      bs_big := fc_bs_big h
      g_nonneg := h.G0
      g_bs := fc_g_bs h
      bs_budget := fc_bs_budget h
      kappa_scale := toE (hKap.pow 100) (by decide)
      kappa_time := hKt.trans (hEP.trans (le_self_pow₀ hP1 (by norm_num)))
      lists := fc_lists _ _
      moduli := fc_moduli h
      moduli_big := fc_moduli_big h
      lists_le := fc_lists_le h
      LN_nonneg := fc_LN h
      loss := fc_loss h
      Ls_loss := fc_Ls_loss h
      Ls_moduli := fc_Ls_moduli h
      Ls_nonneg := h.Ls0
      Bd_six := fc_Bd_six h
      Ls_dim := fc_Ls_dim h
      Rg_Lz := fc_Rg_Lz h
      Rg_Bt := fc_Rg_Bt h
      Rg_three := fc_Rg_three h
      Rg_four := fc_Rg_four h
      H1_Rg := le_refl _
      H2_H1 := le_refl _
      cap := by
        unfold DS.leftPrice returnScale
        rw [← pow_mul]
        exact exp_monotone (hX.trans (pow_le_pow_right₀ hβ1 (by decide)))
      den := hX.trans (le_of_eq hcost.symm)
      H2_cost := hH2.trans (le_of_eq hcost.symm)
      count := hcount.trans (le_of_eq hcost.symm)
      prob := prob_ok (K5 := 505*cHh (budget p w) (B p)*cBx (budget p w))
        (x5 := cBx (budget p w)^5) (fc_gain h) (le_of_eq rfl) hWf }

/-- Astra's statement `SampleContacts`, for every constant and every density. -/
theorem sample_contacts (C₀ : ℕ) (δ₀ : ℝ) : SampleContacts C₀ δ₀ :=
  sample_contacts_of_sizes fun _ _ _ _ _ _ _ call =>
    ⟨_,final_sizes call.forecast.large call.late.ds call.late.size.1⟩

end DX
end FourTerm
