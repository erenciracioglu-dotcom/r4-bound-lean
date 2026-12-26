module

public import FourTermBound.DVXChosen
public import FourTermBound.DVXFinalBills

@[expose] public section

/-!
# The conditions of the final sizes for the chosen scales, one by one

Written by Claude (step C7 for `SampleContacts`, layer B of the final step).
For `100 ≤ b ≤ β` (`Base β b`) each condition of `FinalSizes` that does not
mention the numbers `E p`, `P p`, `T p` or the three budgets of the problem is
proved for the scales of `DVXChosen`, in the form in which it occurs in
`FinalSizes` with `b` for `B p` and `β` for `budget p w`. Most hold because a
scale is the sum of its lower bounds; the others use `DVXFinalBills`.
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

/-- The two numbers of the choice: `100 ≤ b ≤ β`. -/
structure Base (β b : ℝ) : Prop where
  big : 100 ≤ β
  low : 100 ≤ b
  le : b ≤ β

variable {β b : ℝ}

namespace Base

lemma b0 (h : Base β b) : 0 ≤ b := by linarith only [h.low]
lemma beta0 (h : Base β b) : 0 ≤ β := by linarith only [h.big]
lemma bm0 (h : Base β b) : 0 ≤ cBm β := (cBm_pw h.big).nonneg
lemma Fm0 (h : Base β b) : 0 ≤ cFm β := (cFm_pw h.big).nonneg
lemma F0 (h : Base β b) : 0 ≤ (cBm β^35)^320 := h.Fm0
lemma Lw0 (h : Base β b) : 0 ≤ cLw β b := (cLw_pw h.big h.b0 h.le).nonneg
lemma Bc0 (h : Base β b) : 0 ≤ cBc β b := (cBc_pw h.big h.b0 h.le).nonneg
lemma W0 (h : Base β b) : 0 ≤ cW β b := (cW_pw h.big h.b0 h.le).nonneg
lemma Cc0 (h : Base β b) : 0 ≤ cCc β b := (cCc_pw h.big h.b0 h.le).nonneg
lemma L20 (h : Base β b) : 0 ≤ cL2 β b := (cL2_pw h.big h.b0 h.le).nonneg
lemma Bs0 (h : Base β b) : 0 ≤ cBs β b := (cBs_pw h.big h.b0 h.le).nonneg
lemma Ht0 (h : Base β b) : 0 ≤ cHt β b := (cHt_pw h.big h.b0 h.le).nonneg
lemma Bt0 (h : Base β b) : 0 ≤ cBt β b := (cBt_pw h.big h.b0 h.le).nonneg
lemma Tau0 (h : Base β b) : 0 ≤ cTau β b := (cTau_pw h.big h.b0 h.le).nonneg
lemma Lz0 (h : Base β b) : 0 ≤ cLz β b := (cLz_pw h.big h.b0 h.le).nonneg
lemma Dm0 (h : Base β b) : 0 ≤ b + b*(b + 1) := (cDm_pw h.big h.b0 h.le).nonneg
lemma Bd0 (h : Base β b) : 0 ≤ cBd β b := (cBd_pw h.big h.b0 h.le).nonneg
lemma Bx0 (h : Base β b) : 0 ≤ cBx β := (cBx_pw h.big).nonneg
lemma Hh0 (h : Base β b) : 0 ≤ cHh β b := (cHh_pw h.big h.b0 h.le).nonneg
lemma Rm0 (h : Base β b) : 0 ≤ cRm β b := (cRm_pw h.big h.b0 h.le).nonneg
lemma G0 (h : Base β b) : 0 ≤ cG β b := (cG_pw h.big h.b0 h.le).nonneg
lemma Sl0 (h : Base β b) : 0 ≤ cSl β b := (cSl_pw h.big h.b0 h.le).nonneg
lemma K600 (h : Base β b) : 0 ≤ (β^5*cSl β b)^60 :=
  pow_nonneg (mul_nonneg (pow_nonneg h.beta0 5) h.Sl0) 60
lemma Lc0 (h : Base β b) : 0 ≤ 2*(β^5*cSl β b)^60 + 3 := by linarith only [h.K600]
lemma Lq0 (h : Base β b) : 0 ≤ cLq β b := (cLq_pw h.big h.b0 h.le).nonneg
lemma Ls0 (h : Base β b) : 0 ≤ cLs β b := (cLs_pw h.big h.b0 h.le).nonneg
lemma x50 (h : Base β b) : 0 ≤ cBx β^5 := pow_nonneg h.Bx0 5

end Base

lemma fc_budget_bm (h : Base β b) : β ≤ cBm β :=
  le_self_pow₀ (by linarith only [h.big]) (by norm_num)

lemma fc_bm_big (h : Base β b) : (10:ℝ)^600 ≤ cBm β := by
  have e : (10:ℝ)^600 = ((10:ℝ)^2)^300 := by rw [← pow_mul]
  have e2 : ((10:ℝ)^2) = 100 := by norm_num
  rw [e,e2]
  exact (pow_le_pow_left₀ (by norm_num) h.big 300).trans
    (pow_le_pow_right₀ (by linarith only [h.big]) (by norm_num))

lemma fc_tau_bm (h : Base β b) : 2 * cBm β^7000000 ≤ cTau β b := by
  unfold cTau
  linarith only [h.b0,h.Bc0,h.Bs0]

lemma fc_small (h : Base β b) : b^5 + 2 ≤ cBm β^2/2 := by
  have h1 := bm_room h.big
  have h2 : b^5 ≤ β^5 := pow_le_pow_left₀ h.b0 h.le 5
  have h3 : β^5 ≤ β^14 := pow_le_pow_right₀ (by linarith only [h.big]) (by norm_num)
  unfold cBm
  linarith only [h1,h2,h3]

lemma fc_cut (h : Base β b) : 2 * exp (-(cBm β^2/2)) ≤ Signal.cutoff b := by
  unfold Signal.cutoff
  apply two_exp_neg
  have h1 := bm_room h.big
  have h2 : b^14 ≤ β^14 := pow_le_pow_left₀ h.b0 h.le 14
  unfold cBm
  linarith only [h1,h2]

lemma fc_win (h : Base β b) : 2 * exp (-(cBm β^2/2)) < DI.threshold b := by
  unfold DI.threshold
  have h1 := two_exp_neg (x := cBm β^2/2) (y := b^5 + 1) (by linarith only [fc_small h])
  have h2 : exp (-(b^5 + 1)) < exp (-(b^5)) := exp_lt_exp.mpr (by linarith only)
  exact lt_of_le_of_lt h1 h2

lemma fc_four (h : Base β b) : 4 * exp (-(cBm β^2/2)) ≤ exp (-(b^5)) :=
  four_exp_neg (fc_small h)

lemma fc_Lw_bm (h : Base β b) : 2 * cBm β^52500 ≤ cLw β b := by
  unfold cLw
  linarith only [h.Fm0,h.b0]

lemma fc_room_Lw (h : Base β b) : b ≤ cLw β b := by
  unfold cLw
  have h1 : 0 ≤ cBm β^52500 := pow_nonneg h.bm0 _
  linarith only [h.Fm0,h1]

lemma fc_room_F (h : Base β b) : (cBm β^35)^320 ≤ cLw β b := by
  unfold cLw cFm
  have h1 : 0 ≤ cBm β^52500 := pow_nonneg h.bm0 _
  linarith only [h.b0,h1]

lemma fc_X0 (h : Base β b) : 0 ≤ (7*(b + (cBm β^35)^320)+4)*(cLw β b + cLw β b) :=
  mul_nonneg (by linarith only [h.F0,h.b0]) (by linarith only [h.Lw0])

lemma fc_Y0 (h : Base β b) : 0 ≤ (12*b+9)*cLw β b :=
  mul_nonneg (by linarith only [h.b0]) h.Lw0

lemma fc_room_Bc (h : Base β b) : cLw β b ≤ cBc β b := by
  unfold cBc cFm
  linarith only [fc_X0 h,fc_Y0 h]

lemma fc_room_stacked (h : Base β b) :
    (7*(b + (cBm β^35)^320)+4)*(cLw β b + cLw β b) ≤ cBc β b := by
  unfold cBc cFm
  linarith only [h.Lw0,fc_Y0 h]

lemma fc_room_section (h : Base β b) : (12*b+9)*cLw β b ≤ cBc β b := by
  unfold cBc cFm
  linarith only [h.Lw0,fc_X0 h]

lemma fc_room_edges (h : Base β b) : 8*cBc β b + 1 ≤ cTau β b - b := by
  unfold cTau
  have h1 : 0 ≤ cBm β^7000000 := pow_nonneg h.bm0 _
  linarith only [h1,h.Bs0]

lemma fc_bBc0 (h : Base β b) : 0 ≤ b*(9*cBc β b) :=
  mul_nonneg h.b0 (by linarith only [h.Bc0])

lemma fc_room_slow (h : Base β b) : 9*cBc β b ≤ cCc β b := by
  unfold cCc
  linarith only [fc_bBc0 h,h.b0,h.W0]

lemma fc_room_rat (h : Base β b) : b*(9*cBc β b) ≤ cCc β b := by
  unfold cCc
  linarith only [h.Bc0,h.b0,h.W0]

lemma fc_Cc_big (h : Base β b) : 100 ≤ cCc β b := by
  unfold cCc
  linarith only [fc_bBc0 h,h.Bc0,h.low,h.W0]

lemma fc_W_Cc (h : Base β b) : cW β b ≤ cCc β b := by
  unfold cCc
  linarith only [fc_bBc0 h,h.Bc0,h.b0]

lemma fc_step_Cc (h : Base β b) : b ≤ cCc β b + 1 := by
  unfold cCc
  linarith only [fc_bBc0 h,h.Bc0,h.W0]

lemma fc_L2_low (h : Base β b) : 4*b + b^10 ≤ cL2 β b := by
  unfold cL2
  linarith only [h.Cc0,h.Fm0]

lemma fc_L2_Cc (h : Base β b) : 8*(cCc β b+1) ≤ 7*cL2 β b := by
  unfold cL2
  have h1 : 0 ≤ b^10 := pow_nonneg h.b0 _
  linarith only [h.Cc0,h.b0,h1,h.Fm0]

lemma fc_L2_dim (h : Base β b) : b ≤ cL2 β b := by
  have h1 : 0 ≤ b^10 := pow_nonneg h.b0 _
  linarith only [fc_L2_low h,h1,h.b0]

lemma fc_L2_F (h : Base β b) : (cBm β^35)^320 ≤ cL2 β b := by
  unfold cL2 cFm
  have h1 : 0 ≤ b^10 := pow_nonneg h.b0 _
  linarith only [h.Cc0,h.b0,h1]

lemma fc_L2_count (h : Base β b) : 2 * b * exp (b + (b^10 + b)) ≤ exp (cL2 β b) :=
  count_ok (fc_L2_low h)

lemma fc_FL0 (h : Base β b) : 0 ≤ (cBm β^35)^320*cL2 β b := mul_nonneg h.F0 h.L20

lemma fc_FbL0 (h : Base β b) : 0 ≤ (cBm β^35)^320*(b*(7*cL2 β b)) :=
  mul_nonneg h.F0 (mul_nonneg h.b0 (by linarith only [h.L20]))

lemma fc_Bs_one (h : Base β b) :
    cL2 β b+(2*(cBm β^35)^320*cL2 β b+22*cL2 β b) ≤ cBs β b := by
  unfold cBs cFm
  linarith only [fc_FL0 h,fc_FbL0 h,h.Cc0]

lemma fc_Bs_two (h : Base β b) :
    4*(cBm β^35)^320*cL2 β b+(cBm β^35)^320*(b*(7*cL2 β b)) ≤ cBs β b := by
  unfold cBs cFm
  linarith only [fc_FL0 h,h.L20,h.Cc0]

lemma fc_Bs_Cc (h : Base β b) : cCc β b ≤ cBs β b := by
  unfold cBs cFm
  linarith only [fc_FL0 h,fc_FbL0 h,h.L20]

lemma fc_Bs_edges (h : Base β b) : 6*cBs β b + 1 ≤ cTau β b - b := by
  unfold cTau
  have h1 : 0 ≤ cBm β^7000000 := pow_nonneg h.bm0 _
  linarith only [h1,h.Bc0]

lemma fc_Ht_Bs (h : Base β b) : 16*cBs β b ≤ cHt β b := by
  unfold cHt
  linarith only [h.Cc0]

lemma fc_Ht_Cc (h : Base β b) : cCc β b ≤ cHt β b := by
  unfold cHt
  linarith only [h.Bs0]

lemma fc_bHt0 (h : Base β b) : 0 ≤ (4*b+2)*cHt β b :=
  mul_nonneg (by linarith only [h.b0]) h.Ht0

lemma fc_Bt_Ht (h : Base β b) : (4*b+2)*cHt β b ≤ cBt β b := by
  unfold cBt
  linarith only [h.b0,h.Ht0]

lemma fc_Bt_big (h : Base β b) : b ≤ cBt β b := by
  unfold cBt
  linarith only [fc_bHt0 h,h.Ht0]

lemma fc_Bt_ge (h : Base β b) : cHt β b ≤ cBt β b := by
  unfold cBt
  linarith only [fc_bHt0 h,h.b0]

lemma fc_Lz_tau (β b : ℝ) : cTau β b + 2 * b + 1 ≤ cLz β b := le_of_eq rfl

lemma fc_Bd_eight (h : Base β b) : 8*(cBt β b + cLz β b) ≤ cBd β b := by
  unfold cBd cDm
  have h1 : 0 ≤ b^5 := pow_nonneg h.b0 _
  linarith only [h.Dm0,h1]

lemma fc_Bd_dim (h : Base β b) : b + b*(b + 1) ≤ 12*cBd β b := by
  unfold cBd cDm
  have h1 : 0 ≤ b^5 := pow_nonneg h.b0 _
  linarith only [h.Bt0,h.Lz0,h1,h.Dm0]

lemma fc_Bd_six (h : Base β b) : b^5 ≤ 12*cBd β b/2 := by
  unfold cBd cDm
  have h1 : 0 ≤ b^5 := pow_nonneg h.b0 _
  linarith only [h.Bt0,h.Lz0,h.Dm0,h1]

lemma fc_menu (h : Base β b) : DN.Menu.Budget (cBx β) (cHh β b) (cRm β b) where
  big := h.big.trans (le_self_pow₀ (by linarith only [h.big]) (by norm_num))
  high := by
    unfold cHh
    linarith only [h.Bd0]
  room := le_of_eq rfl

lemma fc_bx_big (h : Base β b) : b ≤ cBx β :=
  h.le.trans (le_self_pow₀ (by linarith only [h.big]) (by norm_num))

lemma fc_Hh_Bd (h : Base β b) : 8*cBd β b ≤ cHh β b := by
  unfold cHh
  linarith only [h.x50]

lemma fc_tiny (h : Base β b) :
    100*(12*cBd β b)*(1 + (b + b*(b + 1))) + 1 ≤ cBx β^5 := by
  have hDm := cDm_pw h.big h.b0 h.le
  unfold cDm at hDm
  have hx : Pw β (10501400006*5) (100*(12*cBd β b)*(1 + (b + b*(b + 1))) + 1) :=
    ((((Pw.n1 h.big).mul ((Pw.n1 h.big).mul (cBd_pw h.big h.b0 h.le))).mul
    ((Pw.n1 h.big).add h.big hDm)).add h.big (Pw.n1 h.big)).mono h.big (by decide)
  have e : cBx β^5 = β^(10501400006*5) := by
    unfold cBx
    rw [← pow_mul]
  rw [e]
  exact hx.le

lemma fc_beta23 (h : Base β b) : 0 ≤ β^23 := pow_nonneg h.beta0 _

lemma fc_bs_tau (h : Base β b) : cTau β b ≤ cSl β b := by
  unfold cSl
  linarith only [h.b0,h.Rm0,h.G0,fc_beta23 h]

lemma fc_bs_rm (h : Base β b) : b + cRm β b ≤ cSl β b := by
  unfold cSl
  linarith only [h.Tau0,h.G0,fc_beta23 h]

lemma fc_bs_big (h : Base β b) : 100 ≤ cSl β b := by
  unfold cSl
  linarith only [h.Tau0,h.b0,h.Rm0,h.G0,fc_beta23 h]

lemma fc_g_bs (h : Base β b) : cG β b ≤ cSl β b := by
  unfold cSl
  linarith only [h.Tau0,h.b0,h.Rm0,fc_beta23 h]

lemma fc_bs_budget (h : Base β b) : β^23 ≤ cSl β b := by
  unfold cSl
  linarith only [h.Tau0,h.b0,h.Rm0,h.G0]

lemma fc_lists (β b : ℝ) :
    exp (2*(β^5*cSl β b)^60 + 3) ≤ ((⌈exp (cLc β b)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _

lemma fc_K60 (h : Base β b) : (β^5*cSl β b)^60 ≤ cLq β b := by
  unfold cLq cLc cKap
  linarith only [h.K600,h.x50,h.b0]

lemma fc_moduli (h : Base β b) :
    exp ((β^5*cSl β b)^60) ≤ ((⌈exp (cLq β b)⌉₊ : ℕ) : ℝ) :=
  (exp_monotone (fc_K60 h)).trans (Nat.le_ceil _)

lemma fc_moduli_big (h : Base β b) : 100 ≤ ⌈exp (cLq β b)⌉₊ := by
  have h1 : (272:ℝ) ≤ cLq β b := by
    unfold cLq cLc cKap
    linarith only [h.K600,h.x50,h.b0]
  have h2 : (100:ℝ) ≤ exp (cLq β b) := by linarith only [add_one_le_exp (cLq β b),h1]
  have h3 : (100:ℝ) ≤ ((⌈exp (cLq β b)⌉₊ : ℕ) : ℝ) := h2.trans (Nat.le_ceil _)
  exact_mod_cast h3

lemma fc_lists_le (h : Base β b) :
    ((⌈exp (cLc β b)⌉₊ : ℕ) : ℝ) ≤ exp (cLc β b + 1) :=
  ceil_exp_le h.Lc0

lemma fc_LN (h : Base β b) : 0 ≤ cLc β b + 1 := by
  have h1 : 0 ≤ cLc β b := h.Lc0
  linarith only [h1]

lemma fc_loss (h : Base β b) :
    b/((⌈exp (cLq β b)⌉₊ : ℕ) : ℝ) +
      exp (2*(β^5*cSl β b)^60 + 3) * (16 * b / ((⌈exp (cLq β b)⌉₊ : ℕ) : ℝ)) ≤
      DI.threshold (cBx β)/(16*exp (2*(β^5*cSl β b)^60 + 3)) := by
  unfold DI.threshold
  exact loss_ok h.b0 h.Lc0
    (le_of_eq rfl : 2*(2*(β^5*cSl β b)^60 + 3) + cBx β^5 + b + 272 ≤ cLq β b) (Nat.le_ceil _)

lemma fc_Ls_loss (h : Base β b) :
    exp (-cLs β b) ≤ DI.threshold (cBx β)/(16*exp (2*(β^5*cSl β b)^60 + 3)) := by
  unfold DI.threshold
  apply ls_loss_ok
  unfold cLs cLq cLc cKap
  linarith only [h.Rm0,h.b0,h.K600,h.x50]

lemma fc_Ls_moduli (h : Base β b) :
    exp (cRm β b) * (((⌈exp (cLq β b)⌉₊ : ℕ) : ℝ))^4 ≤ exp (cLs β b) :=
  ls_moduli_ok h.Lq0 (by
    unfold cLs
    linarith only [h.b0])

lemma fc_Ls_dim (h : Base β b) : b ≤ cLs β b := by
  unfold cLs
  linarith only [h.Rm0,h.Lq0]

lemma fc_third0 (h : Base β b) :
    0 ≤ cBd β b + (11*(12*cBd β b) +
      (2*(b + b*(b + 1))*(11*(12*cBd β b)) + (3*cLs β b + cLz β b + 1)) + 1) := by
  have h1 : 0 ≤ (b + b*(b + 1))*cBd β b := mul_nonneg h.Dm0 h.Bd0
  linarith only [h1,h.Bd0,h.Ls0,h.Lz0]

lemma fc_Rg_Lz (h : Base β b) : cLz β b ≤ cRg β b := by
  unfold cRg cDm
  linarith only [fc_third0 h,h.Bt0,h.Lz0]

lemma fc_Rg_Bt (h : Base β b) : cBt β b ≤ cRg β b := by
  unfold cRg cDm
  linarith only [fc_third0 h,h.Bt0,h.Lz0]

lemma fc_Rg_three (h : Base β b) :
    cBd β b + (11*(12*cBd β b) +
      (2*(b + b*(b + 1))*(11*(12*cBd β b)) + (3*cLs β b + cLz β b + 1)) + 1) ≤ cRg β b := by
  unfold cRg cDm
  linarith only [h.Bt0,h.Lz0]

lemma fc_Rg_four (h : Base β b) : 2*cBt β b + 2*cLz β b ≤ cRg β b := by
  unfold cRg cDm
  linarith only [fc_third0 h,h.Bt0,h.Lz0]

lemma fc_gain (h : Base β b) : exp (-(cW β b))/8 ≤ cGain β b := by
  unfold cGain cW cFm DI.threshold
  exact gain_ge (fc_four h)

lemma fc_card (h : Base β b) :
    exp (cCc β b) * (2*exp (-(3*(cCc β b+1)))) <
      (DI.threshold b - 2 * exp (-(cBm β^2/2))) * exp (-(listCost (cBm β^35))) / 2 *
        exp (-(b*(b + (cBm β^35)^320)^2*(3*cLw β b))) / 2 :=
  card_ok (fc_W_Cc h) (fc_Cc_big h) (fc_gain h)

end DX
end FourTerm
