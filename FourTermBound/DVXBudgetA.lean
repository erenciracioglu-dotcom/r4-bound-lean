module

public import FourTermBound.DVXParams

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option exponentiation.threshold 30000

open Grid
namespace DX
open DG DG.Pairing DC DI.Sample DB CZ ShiftRoth

/-- The algebra behind the bound for the cost of the family. -/
lemma lam_alg {cg sr lsr x len y ly A B : ℝ} (hy1 : 1 ≤ y) (hly : 1 ≤ ly) (hA : 0 ≤ A)
    (hB : 1 ≤ B) (hcg : cg ≤ A*(y^4*ly) + 4*(B*y^3)) (hsr : sr ≤ B*y^3)
    (hlsr0 : 0 ≤ lsr) (hlsr : lsr ≤ 4*ly) (hx0 : 0 ≤ x) (hxy : 5000*x ≤ y)
    (hlen : len ≤ y) :
    27*cg + sr*(6 + lsr + 60000*x) + 121800*x + 12*len + 63 ≤ (27*A + 230*B)*(y^4*ly) := by
  have hy0 : 0 ≤ y := le_trans zero_le_one hy1
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hz1 : 1 ≤ y^4*ly := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hy1) hly
  have hy34 : y^3 ≤ y^4 := pow_le_pow_right₀ hy1 (by norm_num)
  have hy4 : y^4 ≤ y^4*ly := le_mul_of_one_le_right (pow_nonneg hy0 4) hly
  have h3 : y^3 ≤ y^4*ly := hy34.trans hy4
  have h3l : y^3*ly ≤ y^4*ly := mul_le_mul_of_nonneg_right hy34 (le_trans zero_le_one hly)
  have h1 : y ≤ y^4*ly := (le_self_pow₀ hy1 (by norm_num)).trans hy4
  have hs : sr*(6 + lsr + 60000*x) ≤ (B*y^3)*(6 + 4*ly + 12*y) :=
    mul_le_mul hsr (by linarith only [hlsr,hxy]) (by linarith only [hlsr0,hx0])
      (mul_nonneg hB0 (pow_nonneg hy0 3))
  have hB3 : B*y^3 ≤ B*(y^4*ly) := mul_le_mul_of_nonneg_left h3 hB0
  have hB3l : B*(y^3*ly) ≤ B*(y^4*ly) := mul_le_mul_of_nonneg_left h3l hB0
  have hB4 : B*y^4 ≤ B*(y^4*ly) := mul_le_mul_of_nonneg_left hy4 hB0
  have hBz : y^4*ly ≤ B*(y^4*ly) := le_mul_of_one_le_left (le_trans zero_le_one hz1) hB
  have hAz : 0 ≤ A*(y^4*ly) := mul_nonneg hA (le_trans zero_le_one hz1)
  linarith only [hcg,hs,hB3,hB3l,hB4,hBz,h1,hz1,hxy,hlen,hAz]

/-- The constant in the bound for the logarithm of the cost of the
family. -/
def cLam : ℝ := 27*10^567 + 230*10^544

lemma cLam_nonneg : 0 ≤ cLam := by
  unfold cLam
  positivity

/-- The logarithm of the cost of the family is of order `y^4 log y`,
`y = b^40`. -/
lemma lam_le {b x len y : ℝ} (hD : (10:ℝ)^600 ≤ b) (hb : b^40 = y)
    (hy : (10:ℝ)^24000 ≤ y) (hx0 : 0 ≤ x) (hxy : 5000*x ≤ y) (hlen : len ≤ y) :
    famLog b x len ≤ cLam * (y^4 * log y) := by
  have hy1 : 1 ≤ y := le_trans (one_le_pow₀ (by norm_num)) hy
  have hy0 : 0 ≤ y := le_trans zero_le_one hy1
  have hlb := one_le_log hD
  have hly : log y = 40 * log b := by
    rw [← hb,Real.log_pow]
    norm_num
  have hly1 : 1 ≤ log y := by rw [hly]; linarith only [hlb]
  have hlb' : log b ≤ log y := by rw [hly]; linarith only [hlb]
  have hsr1 := sr_one b
  have hsr := sharpRank_le hD
  have e3 : b^120 = (b^40)^3 := by ring
  rw [e3,hb] at hsr
  have hgap := sharpGap_le hD
  have e4 : b^160 = (b^40)^4 := by ring
  rw [e4,hb] at hgap
  have hgap' : sharpGap b ≤ 10^567*(y^4*log y) :=
    hgap.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlb' (pow_nonneg hy0 4)) (by positivity))
  have hcg : cellGap b ≤ 10^567*(y^4*log y) + 4*(10^544*y^3) := by
    unfold cellGap
    linarith only [hgap',hsr]
  have h544 : (10:ℝ)^544 ≤ y := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hy
  have hsr4 : DG.Model.sharpRank b ≤ y^4 := by
    have e : y^4 = y * y^3 := by ring
    rw [e]
    exact hsr.trans (mul_le_mul_of_nonneg_right h544 (pow_nonneg hy0 3))
  have hlsr : log (DG.Model.sharpRank b) ≤ 4*log y := by
    have h := Real.log_le_log (lt_of_lt_of_le one_pos hsr1) hsr4
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have key := lam_alg (A := 10^567) (B := 10^544) hy1 hly1 (by positivity)
    (one_le_pow₀ (by norm_num)) hcg hsr
    (Real.log_nonneg hsr1) hlsr hx0 hxy hlen
  unfold cLam
  refine le_trans (le_of_eq ?_) key
  unfold famLog
  ring

lemma famLog_one {b x len : ℝ} (hD : (10:ℝ)^600 ≤ b) (hx0 : 0 ≤ x) (hlen0 : 0 ≤ len) :
    1 ≤ famLog b x len := by
  have hcg := cellGap_nonneg hD
  have hsr1 := sr_one b
  have hse := mul_nonneg (le_trans zero_le_one hsr1)
    (show 0 ≤ 5 + log (DG.Model.sharpRank b) + 60000*x by
      linarith only [Real.log_nonneg hsr1,hx0])
  unfold famLog
  linarith only [hse,hcg,hsr1,hx0,hlen0]

/-- A lower bound for the chosen `v`. -/
lemma v_low {a p b len : ℝ} (hD : (10:ℝ)^600 ≤ b) (hx0 : 0 ≤ a*p) (hlen0 : 0 ≤ len) :
    40000*(a*p) ≤ vChoice a p b len := by
  have hΛ := famLog_one (b := b) hD hx0 hlen0
  have hn20 : 20000*(a*p) ≤ ((DB.slots a p : ℕ):ℝ) := by
    unfold DB.slots
    exact (le_of_eq (by ring)).trans (Nat.le_ceil _)
  unfold vChoice
  have h1 := mul_le_mul hn20 hΛ zero_le_one (Nat.cast_nonneg (DB.slots a p))
  linarith only [h1]

/-- The number of slots is at most `5 y`. -/
lemma slots_le {a p y : ℝ} (hx0 : 0 ≤ a*p) (hxy : 5000*(a*p) ≤ y) (hy1 : 1 ≤ y) :
    ((DB.slots a p : ℕ):ℝ) ≤ 5*y := by
  have hc := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 20000*a*p by linarith only [hx0])
  have hslot : ((DB.slots a p : ℕ):ℝ) < 20000*a*p + 1 := hc
  linarith only [hslot,hxy,hy1]

/-- An upper bound for the chosen `v`: of order `y^5 log y`. -/
lemma v_le {a p b len y : ℝ} (hD : (10:ℝ)^600 ≤ b) (hb : b^40 = y)
    (hy : (10:ℝ)^24000 ≤ y) (hx0 : 0 ≤ a*p) (hxy : 5000*(a*p) ≤ y) (hlen : len ≤ y) :
    vChoice a p b len ≤ 10*cLam*(y^5*log y) := by
  have hy1 : 1 ≤ y := le_trans (one_le_pow₀ (by norm_num)) hy
  have hy0 : 0 ≤ y := le_trans zero_le_one hy1
  have hΛ := lam_le hD hb hy hx0 hxy hlen
  have hn := slots_le hx0 hxy hy1
  have hz0 : 0 ≤ cLam*(y^4*log y) :=
    mul_nonneg cLam_nonneg (mul_nonneg (pow_nonneg hy0 4) (Real.log_nonneg hy1))
  unfold vChoice
  have h1 : ((DB.slots a p : ℕ):ℝ) * famLog b (a*p) len ≤ (5*y) * (cLam*(y^4*log y)) :=
    (mul_le_mul_of_nonneg_left hΛ (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hn hz0)
  have e : 10*cLam*(y^5*log y) = 2*((5*y) * (cLam*(y^4*log y))) := by ring
  rw [e]
  linarith only [h1]

lemma w_one {Lc ℓ : ℝ} (hL : 1 ≤ Lc) (hl : 1 ≤ ℓ) : 1 ≤ Lc^8*ℓ :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) hl

lemma w_pow4 {Lc ℓ : ℝ} (hL : 1 ≤ Lc) (hl : 1 ≤ ℓ) : (Lc^8*ℓ)^4 ≤ Lc^120*ℓ^18 := by
  rw [mul_pow,← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ hL (by norm_num)) (pow_le_pow_right₀ hl (by norm_num))
    (pow_nonneg (le_trans zero_le_one hl) _) (pow_nonneg (le_trans zero_le_one hL) _)

lemma w_pow5 {Lc ℓ : ℝ} (hL : 1 ≤ Lc) (hl : 1 ≤ ℓ) : (Lc^8*ℓ)^5 ≤ Lc^120*ℓ^18 := by
  rw [mul_pow,← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ hL (by norm_num)) (pow_le_pow_right₀ hl (by norm_num))
    (pow_nonneg (le_trans zero_le_one hl) _) (pow_nonneg (le_trans zero_le_one hL) _)

lemma w_cube (Lc ℓ : ℝ) : ((Lc^8*ℓ)^5*ℓ)^3 = Lc^120*ℓ^18 := by ring

lemma w_46 {Lc ℓ : ℝ} (hL : 1 ≤ Lc) (hl0 : 0 ≤ ℓ) (hlL : ℓ ≤ Lc) :
    (Lc^8*ℓ)^5*ℓ ≤ Lc^46 := by
  have e : (Lc^8*ℓ)^5*ℓ = Lc^40*ℓ^6 := by ring
  have e2 : Lc^46 = Lc^40*Lc^6 := by ring
  rw [e,e2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hlL 6)
    (pow_nonneg (le_trans zero_le_one hL) _)

lemma exp_one_le_four : exp 1 ≤ 4 := by
  have h := Real.add_one_le_exp (-(1/2:ℝ))
  have hpos := exp_pos (1/2:ℝ)
  have he : exp (1/2:ℝ) * exp (-(1/2:ℝ)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have h' : (1/2:ℝ) ≤ exp (-(1/2:ℝ)) := by linarith only [h]
  have h2 : exp (1/2:ℝ) ≤ 2 := by
    have h3 := mul_le_mul_of_nonneg_left h' hpos.le
    rw [he] at h3
    linarith only [h3]
  have e1 : exp (1:ℝ) = exp (1/2) * exp (1/2) := by
    rw [← exp_add]
    norm_num
  rw [e1]
  exact (mul_le_mul h2 h2 hpos.le (by norm_num)).trans_eq (by norm_num)

/-- The logarithms of the complexity. -/
lemma log_facts {Lc : ℝ} (hL : 2 ≤ Lc) :
    1 ≤ log (2*Lc) ∧ log (2*Lc) ≤ Lc ∧ log Lc ≤ log (2*Lc) ∧ log Lc ≤ Lc := by
  have hL0 : 0 < Lc := by linarith only [hL]
  have h1 : 1 ≤ log (2*Lc) :=
    (Real.le_log_iff_exp_le (by linarith only [hL])).mpr
      (exp_one_le_four.trans (by linarith only [hL]))
  have h2 : log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith only [Real.add_one_le_exp (1:ℝ)])
  have h3 : log Lc ≤ Lc - 1 := Real.log_le_sub_one_of_pos hL0
  have h4 : log (2*Lc) = log 2 + log Lc := Real.log_mul (by norm_num) hL0.ne'
  have h5 : 0 ≤ log (2:ℝ) := Real.log_nonneg (by norm_num)
  exact ⟨h1,by linarith only [h2,h3,h4],by linarith only [h4,h5],by linarith only [h3]⟩

/-- The size of `y` against the budget. -/
lemma y_le {Y0 a p P w y : ℝ} (hY0 : 0 ≤ Y0) (ha0 : 0 ≤ a) (hpw : 4*p ≤ P*w) (hw1 : 1 ≤ w)
    (hy : y = Y0 + 5000*(a*p)) : y ≤ (Y0 + 1250*a*P)*w := by
  have h1 := mul_le_mul_of_nonneg_left hpw ha0
  have h2 : Y0 ≤ Y0*w := le_mul_of_one_le_right hY0 hw1
  linarith only [h1,h2,hy]

/-- The logarithm of `y` against the logarithm in the budget. -/
lemma logy_le {y Y1 Lc ℓ : ℝ} (hy1 : 1 ≤ y) (hY1 : 1 ≤ Y1) (hyw : y ≤ Y1*(Lc^8*ℓ))
    (hL : 1 ≤ Lc) (hl1 : 1 ≤ ℓ) (hLl : log Lc ≤ ℓ) : log y ≤ (log Y1 + 9)*ℓ := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy1
  have hL0 : 0 < Lc := lt_of_lt_of_le one_pos hL
  have hl0 : 0 < ℓ := lt_of_lt_of_le one_pos hl1
  have hY0 : 0 < Y1 := lt_of_lt_of_le one_pos hY1
  have h1 := Real.log_le_log hy0 hyw
  rw [Real.log_mul hY0.ne' (mul_pos (pow_pos hL0 8) hl0).ne',
    Real.log_mul (pow_pos hL0 8).ne' hl0.ne',Real.log_pow] at h1
  push_cast at h1
  have h2 : log ℓ ≤ ℓ := by linarith only [Real.log_le_sub_one_of_pos hl0]
  have h3 : log Y1 ≤ log Y1 * ℓ := le_mul_of_one_le_right (Real.log_nonneg hY1) hl1
  linarith only [h1,h2,h3,hLl]

end DX
end FourTerm
