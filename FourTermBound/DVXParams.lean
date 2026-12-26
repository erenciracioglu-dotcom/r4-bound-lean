module

public import FourTermBound.DVXSingle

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
variable {J : Box}

/-- Fortieth roots of nonnegative numbers. -/
lemma root40 {y : ℝ} (hy : 0 ≤ y) : ∃ b : ℝ, 0 ≤ b ∧ b^40 = y := by
  refine ⟨y^((1:ℝ)/40),Real.rpow_nonneg hy _,?_⟩
  rw [← Real.rpow_natCast,← Real.rpow_mul hy]
  norm_num

lemma twoPow_le_exp (n : ℕ) : (2:ℝ)^n ≤ exp n := by
  have h1 : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h1 n
  rwa [← exp_nat_mul,mul_one] at h2

/-- A number whose fortieth power is at least `10^24000` is at least
`10^600`. -/
lemma base_big {b y : ℝ} (hb0 : 0 ≤ b) (hb : b^40 = y) (hy : (10:ℝ)^24000 ≤ y) :
    (10:ℝ)^600 ≤ b := by
  have h1 : ((10:ℝ)^600)^40 ≤ b^40 := by
    rw [hb,← pow_mul]
    exact hy
  exact (pow_le_pow_iff_left₀ (by positivity) hb0 (by norm_num)).mp h1

lemma inv_sq_le {c τ e k : ℝ} (hτ : 0 < τ) (hlo : exp (-e) ≤ τ) (hc : c ≤ exp k) :
    c/τ^2 ≤ exp (k + 2*e) := by
  rw [div_le_iff₀ (pow_pos hτ 2)]
  have h2 : exp (-e)^2 ≤ τ^2 := pow_le_pow_left₀ (exp_pos _).le hlo 2
  have h3 : exp (k + 2*e) * exp (-e)^2 = exp k := by
    rw [← exp_nat_mul,← exp_add]
    congr 1
    push_cast
    ring
  calc c ≤ exp k := hc
    _ = exp (k + 2*e) * exp (-e)^2 := h3.symm
    _ ≤ exp (k + 2*e) * τ^2 := mul_le_mul_of_nonneg_left h2 (exp_pos _).le

/-- The share of exceptional shifts is small enough. -/
lemma most_ok {y p x m₀ σ : ℝ} (hσ0 : 0 < σ) (hσlo : exp (-(300*x + m₀)) ≤ σ)
    (hy : 32 + 16*m₀ + 4800*x + 4*p ≤ y) :
    exp (-y/2) * (16/σ^2)^4 ≤ exp (-2*p) := by
  have h16 : (16:ℝ) ≤ exp 4 := by
    have h := twoPow_le_exp 4
    norm_num at h
    exact h
  have hs := inv_sq_le hσ0 hσlo h16
  have h4 : (16/σ^2)^4 ≤ exp (4*(4 + 2*(300*x + m₀))) := by
    have h := pow_le_pow_left₀ (div_nonneg (by norm_num) (pow_nonneg hσ0.le 2)) hs 4
    rw [← exp_nat_mul] at h
    push_cast at h
    exact h
  calc exp (-y/2) * (16/σ^2)^4
      ≤ exp (-y/2) * exp (4*(4 + 2*(300*x + m₀))) :=
        mul_le_mul_of_nonneg_left h4 (exp_pos _).le
    _ = exp (-y/2 + 4*(4 + 2*(300*x + m₀))) := (exp_add _ _).symm
    _ ≤ exp (-2*p) := exp_le_exp.mpr (by linarith only [hy])

/-- The loss on the shell of the box is within the allowance. -/
lemma rho_ok {b y p sr : ℝ} {n : ℕ} (hb1 : 1 ≤ b) (hb : b^40 = y) (hy : 26 ≤ y)
    (hsr : sr ≤ exp (4*y)) (hn : (n:ℝ) + 1 ≤ exp (2*y)) (hp : p ≤ y) :
    sr * Mesh.slack b ≤ DB.allowance n p := by
  unfold Mesh.slack DB.allowance
  have hn0 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  rw [le_div_iff₀ hn0]
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy
  have hb180 : 26*y ≤ b^180 := by
    have e : b^180 = (b^40)^4 * b^20 := by ring
    have h20 : 1 ≤ b^20 := one_le_pow₀ hb1
    have h3 : 26 ≤ y^3 := hy.trans (le_self_pow₀ (le_trans (by norm_num) hy) (by norm_num))
    have h4 : 26*y ≤ y^4 := by
      have e4 : y^4 = y^3 * y := by ring
      rw [e4]
      exact mul_le_mul_of_nonneg_right h3 hy0
    rw [e,hb]
    exact h4.trans (le_mul_of_one_le_right (pow_nonneg hy0 4) h20)
  calc sr * exp (-(b^180)) * ((n:ℝ)+1)
      ≤ exp (4*y) * exp (-(b^180)) * exp (2*y) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hsr (exp_pos _).le) hn hn0.le
          (mul_nonneg (exp_pos _).le (exp_pos _).le)
    _ = exp (4*y + -(b^180) + 2*y) := by rw [exp_add,exp_add]
    _ ≤ exp (-20*p) := exp_le_exp.mpr (by linarith only [hb180,hp])

/-- The precision of the pieces. -/
lemma r_ok {sr e : ℝ} {q nb : ℕ} (hq0 : 0 < q) (hq : 8*sr*exp e ≤ q)
    (hnb0 : 0 < nb) (hnb : 64*exp e ≤ nb) :
    4*sr/(q:ℝ) + 16/(nb:ℝ) + 16/(nb:ℝ) ≤ exp (-e) := by
  have hee : exp (-e) * exp e = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq0
  have hnb' : (0:ℝ) < nb := Nat.cast_pos.mpr hnb0
  have h1 : 4*sr/(q:ℝ) ≤ exp (-e)/2 := by
    rw [div_le_iff₀ hq']
    calc 4*sr = exp (-e)/2 * (8*sr*exp e) := by
          rw [show exp (-e)/2 * (8*sr*exp e) = 4*sr*(exp (-e) * exp e) by ring,hee,mul_one]
      _ ≤ exp (-e)/2 * q :=
          mul_le_mul_of_nonneg_left hq (div_nonneg (exp_pos _).le (by norm_num))
  have h2 : 16/(nb:ℝ) ≤ exp (-e)/4 := by
    rw [div_le_iff₀ hnb']
    calc (16:ℝ) = exp (-e)/4 * (64*exp e) := by
          rw [show exp (-e)/4 * (64*exp e) = 16*(exp (-e) * exp e) by ring,hee,mul_one]
      _ ≤ exp (-e)/4 * nb :=
          mul_le_mul_of_nonneg_left hnb (div_nonneg (exp_pos _).le (by norm_num))
  linarith only [h1,h2]

/-- The number of tents. -/
lemma nb_le {e : ℝ} (he : 0 ≤ e) : ((⌈64*exp e⌉₊ + 1 : ℕ) : ℝ) ≤ exp (e + 7) := by
  have h1 : 1 ≤ exp e := one_le_exp he
  have hc := Nat.ceil_lt_add_one
    (show (0:ℝ) ≤ 64*exp e from mul_nonneg (by norm_num) (exp_pos e).le)
  have h7 : (128:ℝ) ≤ exp 7 := by
    have h := twoPow_le_exp 7
    norm_num at h
    exact h
  rw [exp_add]
  push_cast
  calc (⌈64*exp e⌉₊:ℝ) + 1 ≤ 128 * exp e := by linarith only [hc,h1]
    _ ≤ exp e * exp 7 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h7 (exp_pos e).le

/-- The size of the mesh parameter. -/
lemma q_le {sr e : ℝ} (hsr : 1 ≤ sr) (he : 0 ≤ e) :
    2*((⌈8*sr*exp e⌉₊ + 1 : ℕ) : ℝ) + 1 ≤ exp (5 + log sr + e) := by
  have h1 : 1 ≤ exp e := one_le_exp he
  have hsr0 : 0 < sr := lt_of_lt_of_le one_pos hsr
  have hc := Nat.ceil_lt_add_one
    (show (0:ℝ) ≤ 8*sr*exp e from
      mul_nonneg (mul_nonneg (by norm_num) hsr0.le) (exp_pos e).le)
  have h5 : (32:ℝ) ≤ exp 5 := by
    have h := twoPow_le_exp 5
    norm_num at h
    exact h
  have hse : 1 ≤ sr * exp e := one_le_mul_of_one_le_of_one_le hsr h1
  rw [exp_add,exp_add,exp_log hsr0]
  push_cast
  calc 2*((⌈8*sr*exp e⌉₊:ℝ) + 1) + 1 ≤ 32 * (sr * exp e) := by linarith only [hc,hse]
    _ ≤ exp 5 * sr * exp e := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right h5 (mul_nonneg hsr0.le (exp_pos e).le)

/-- The length of the list of cells. -/
lemma cs_le {b : ℝ} (hcg : 0 ≤ cellGap b) :
    (cellSteps b : ℝ) ≤ exp (2*cellGap b + 2) := by
  unfold cellSteps
  have h1 : 1 ≤ exp (2*cellGap b) := one_le_exp (by linarith only [hcg])
  have hc := Nat.ceil_lt_add_one (exp_pos (2*cellGap b)).le
  have h2 : (4:ℝ) ≤ exp 2 := by
    have h := twoPow_le_exp 2
    norm_num at h
    exact h
  rw [exp_add]
  push_cast
  calc (⌈exp (2*cellGap b)⌉₊:ℝ) + 1 ≤ 4 * exp (2*cellGap b) := by linarith only [hc,h1]
    _ ≤ exp (2*cellGap b) * exp 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le

lemma sr_one (b : ℝ) : 1 ≤ DG.Model.sharpRank b := by
  unfold DG.Model.sharpRank DA.Price.level
  exact le_add_of_nonneg_left (by positivity)

/-- The sharp rank against the exponential of `b^40`. -/
lemma sr_exp {b y : ℝ} (hD : (10:ℝ)^600 ≤ b) (hb : b^40 = y) (hy : (10:ℝ)^24000 ≤ y) :
    DG.Model.sharpRank b ≤ exp (4*y) := by
  have h1 := sharpRank_le hD
  have e : b^120 = (b^40)^3 := by ring
  rw [e,hb] at h1
  have h544 : (10:ℝ)^544 ≤ y := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hy
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  have h2 : (10:ℝ)^544*y^3 ≤ y^4 := by
    have e4 : y^4 = y * y^3 := by ring
    rw [e4]
    exact mul_le_mul_of_nonneg_right h544 (pow_nonneg hy0 3)
  have h3 : y ≤ exp y := by linarith only [Real.add_one_le_exp y]
  have h4 : y^4 ≤ exp (4*y) := by
    have h := pow_le_pow_left₀ hy0 h3 4
    rw [← exp_nat_mul] at h
    push_cast at h
    exact h
  exact h1.trans (h2.trans h4)

/-- The cost of the family of kinds is at most `exp Λ` for every `Λ` above
an explicit sum. -/
lemma fam_ok {σ sr cg κ lo eq Λ : ℝ} {cs q nb D₀ : ℕ} (n : ℕ)
    (hσ0 : 0 < σ) (hσlo : exp (-lo) ≤ σ) (hlo : 0 ≤ lo) (hcg : 0 ≤ cg)
    (hcs1 : 1 ≤ cs) (hcs : (cs:ℝ) ≤ exp (2*cg + 2)) (hsr : 0 ≤ sr) (hD : (D₀:ℝ) ≤ sr)
    (heq : 0 ≤ eq) (hq : 2*(q:ℝ) + 1 ≤ exp eq) (hκ : 0 ≤ κ) (hnb : (nb:ℝ) ≤ exp κ)
    (hΛ : 1 + (2*cg + 2) + (1 + 2*(lo + 4*cg + 5)) + sr + 2*(1 + 2*(lo + 4*cg + 5)) +
      sr*eq + κ + κ + cg + 1 ≤ Λ) :
    (1 + 2 * (cs:ℝ) * (2/(σ/(2*(cs:ℝ)^2))^2 *
        (2^D₀ * ((2/(σ/(2*(cs:ℝ)^2))^2)^2 * (2*(q:ℝ)+1)^D₀))) *
      ((nb:ℝ) * (nb:ℝ) * exp cg))^n ≤ exp (n * Λ) := by
  have hcs0 : (0:ℝ) < cs := Nat.cast_pos.mpr hcs1
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have hden : (0:ℝ) < 2*(cs:ℝ)^2 := mul_pos (by norm_num) (pow_pos hcs0 2)
  have hτ0 : 0 < σ/(2*(cs:ℝ)^2) := div_pos hσ0 hden
  have hc2 : (cs:ℝ)^2 ≤ exp (4*cg + 4) := by
    have h := pow_le_pow_left₀ hcs0.le hcs 2
    rw [← exp_nat_mul] at h
    refine h.trans_eq (congrArg exp ?_)
    push_cast
    ring
  have hτlo : exp (-(lo + 4*cg + 5)) ≤ σ/(2*(cs:ℝ)^2) := by
    rw [le_div_iff₀ hden]
    calc exp (-(lo + 4*cg + 5)) * (2*(cs:ℝ)^2)
        ≤ exp (-(lo + 4*cg + 5)) * (exp 1 * exp (4*cg + 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h2 hc2 (pow_nonneg hcs0.le 2) (exp_pos _).le) (exp_pos _).le
      _ = exp (-lo) := by
          rw [← exp_add,← exp_add]
          congr 1
          ring
      _ ≤ σ := hσlo
  have hT := inv_sq_le hτ0 hτlo h2
  have hT0 : 0 ≤ 2/(σ/(2*(cs:ℝ)^2))^2 := div_nonneg (by norm_num) (pow_nonneg hτ0.le 2)
  have hT2 : (2/(σ/(2*(cs:ℝ)^2))^2)^2 ≤ exp (2*(1 + 2*(lo + 4*cg + 5))) := by
    have h := pow_le_pow_left₀ hT0 hT 2
    rw [← exp_nat_mul] at h
    push_cast at h
    exact h
  have h2D : (2:ℝ)^D₀ ≤ exp sr := (twoPow_le_exp D₀).trans (exp_le_exp.mpr hD)
  have hq0 : (0:ℝ) ≤ 2*(q:ℝ)+1 := by positivity
  have hqD : (2*(q:ℝ)+1)^D₀ ≤ exp (sr*eq) := by
    have h := pow_le_pow_left₀ hq0 hq D₀
    rw [← exp_nat_mul] at h
    exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD heq))
  have hnb0 : (0:ℝ) ≤ nb := Nat.cast_nonneg nb
  have hN : 2 * (cs:ℝ) * (2/(σ/(2*(cs:ℝ)^2))^2 *
        (2^D₀ * ((2/(σ/(2*(cs:ℝ)^2))^2)^2 * (2*(q:ℝ)+1)^D₀))) ≤
      exp 1 * exp (2*cg + 2) * (exp (1 + 2*(lo + 4*cg + 5)) *
        (exp sr * (exp (2*(1 + 2*(lo + 4*cg + 5))) * exp (sr*eq)))) :=
    mul_le_mul (mul_le_mul h2 hcs hcs0.le (exp_pos _).le)
      (mul_le_mul hT
        (mul_le_mul h2D
          (mul_le_mul hT2 hqD (pow_nonneg hq0 _) (exp_pos _).le)
          (mul_nonneg (pow_nonneg hT0 _) (pow_nonneg hq0 _)) (exp_pos _).le)
        (mul_nonneg (pow_nonneg (by norm_num) _)
          (mul_nonneg (pow_nonneg hT0 _) (pow_nonneg hq0 _))) (exp_pos _).le)
      (mul_nonneg hT0 (mul_nonneg (pow_nonneg (by norm_num) _)
        (mul_nonneg (pow_nonneg hT0 _) (pow_nonneg hq0 _))))
      (mul_nonneg (exp_pos _).le (exp_pos _).le)
  have hZ : (nb:ℝ) * (nb:ℝ) * exp cg ≤ exp κ * exp κ * exp cg :=
    mul_le_mul_of_nonneg_right (mul_le_mul hnb hnb hnb0 (exp_pos _).le) (exp_pos _).le
  have hE : exp 1 * exp (2*cg + 2) * (exp (1 + 2*(lo + 4*cg + 5)) *
        (exp sr * (exp (2*(1 + 2*(lo + 4*cg + 5))) * exp (sr*eq)))) *
      (exp κ * exp κ * exp cg) =
      exp (1 + (2*cg + 2) + (1 + 2*(lo + 4*cg + 5)) + sr + 2*(1 + 2*(lo + 4*cg + 5)) +
        sr*eq + κ + κ + cg) := by
    simp only [← exp_add]
    congr 1
    ring
  have hE0 : 0 ≤ 1 + (2*cg + 2) + (1 + 2*(lo + 4*cg + 5)) + sr +
      2*(1 + 2*(lo + 4*cg + 5)) + sr*eq + κ + κ + cg := by
    have hse := mul_nonneg hsr heq
    linarith only [hse,hlo,hcg,hsr,hκ]
  have hbase : 1 + 2 * (cs:ℝ) * (2/(σ/(2*(cs:ℝ)^2))^2 *
        (2^D₀ * ((2/(σ/(2*(cs:ℝ)^2))^2)^2 * (2*(q:ℝ)+1)^D₀))) *
      ((nb:ℝ) * (nb:ℝ) * exp cg) ≤ exp Λ := by
    have h1 := mul_le_mul hN hZ
      (mul_nonneg (mul_nonneg hnb0 hnb0) (exp_pos _).le)
      (mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le)
        (mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le
          (mul_nonneg (exp_pos _).le (exp_pos _).le))))
    rw [hE] at h1
    have h3 := one_le_exp hE0
    calc 1 + 2 * (cs:ℝ) * (2/(σ/(2*(cs:ℝ)^2))^2 *
          (2^D₀ * ((2/(σ/(2*(cs:ℝ)^2))^2)^2 * (2*(q:ℝ)+1)^D₀))) *
          ((nb:ℝ) * (nb:ℝ) * exp cg)
        ≤ exp (1 + (2*cg + 2) + (1 + 2*(lo + 4*cg + 5)) + sr +
            2*(1 + 2*(lo + 4*cg + 5)) + sr*eq + κ + κ + cg) +
          exp (1 + (2*cg + 2) + (1 + 2*(lo + 4*cg + 5)) + sr +
            2*(1 + 2*(lo + 4*cg + 5)) + sr*eq + κ + κ + cg) := add_le_add h3 h1
      _ = 2 * exp (1 + (2*cg + 2) + (1 + 2*(lo + 4*cg + 5)) + sr +
            2*(1 + 2*(lo + 4*cg + 5)) + sr*eq + κ + κ + cg) := (two_mul _).symm
      _ ≤ exp 1 * exp (1 + (2*cg + 2) + (1 + 2*(lo + 4*cg + 5)) + sr +
            2*(1 + 2*(lo + 4*cg + 5)) + sr*eq + κ + κ + cg) :=
          mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = exp (1 + (2*cg + 2) + (1 + 2*(lo + 4*cg + 5)) + sr +
            2*(1 + 2*(lo + 4*cg + 5)) + sr*eq + κ + κ + cg + 1) := by
          rw [← exp_add]
          congr 1
          ring
      _ ≤ exp Λ := exp_le_exp.mpr hΛ
  have h0 : 0 ≤ 1 + 2 * (cs:ℝ) * (2/(σ/(2*(cs:ℝ)^2))^2 *
        (2^D₀ * ((2/(σ/(2*(cs:ℝ)^2))^2)^2 * (2*(q:ℝ)+1)^D₀))) *
      ((nb:ℝ) * (nb:ℝ) * exp cg) :=
    add_nonneg zero_le_one (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hcs0.le)
        (mul_nonneg hT0 (mul_nonneg (pow_nonneg (by norm_num) _)
          (mul_nonneg (pow_nonneg hT0 _) (pow_nonneg hq0 _)))))
      (mul_nonneg (mul_nonneg hnb0 hnb0) (exp_pos _).le))
  have h := pow_le_pow_left₀ h0 hbase n
  rwa [← exp_nat_mul] at h

/-- The logarithm of the cost of the family, as an explicit expression in
the parameters. -/
def famLog (b x len : ℝ) : ℝ :=
  1 + (2*cellGap b + 2) + (1 + 2*((300*x + (2*len + 2)) + 4*cellGap b + 5)) +
    DG.Model.sharpRank b + 2*(1 + 2*((300*x + (2*len + 2)) + 4*cellGap b + 5)) +
    DG.Model.sharpRank b * (5 + log (DG.Model.sharpRank b) + 60000*x) +
    (60000*x + 7) + (60000*x + 7) + cellGap b + 1

/-- The parameter `v` of `DB.Single`. -/
def vChoice (a p b len : ℝ) : ℝ := 2 * (DB.slots a p : ℝ) * famLog b (a*p) len

/-- `DB.Single` with every parameter of the construction chosen: what is
left are the conditions that compare the chosen sizes with the budget of a
probe. Here `b` is the parameter of the inverse theorem, tied to the others
by `b^40 = Y0 + 5000 a p` with any `Y0 ≥ 10^24000`. -/
theorem single_of_budget {D : ℕ} {t ε p a b Y0 : ℝ} {f : Residue J → ℝ} (hJ : J.n = 32)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1/4) (hf : Capped f (exp (DC.length t)))
    (hlen0 : 0 ≤ DC.length t) (hlenp : DC.length t ≤ p)
    (ha : 10^6 ≤ a) (haε : 1 ≤ a*ε) (hb0 : 0 ≤ b) (hY0 : (10:ℝ)^24000 ≤ Y0)
    (hb : b^40 = Y0 + 5000*(a*p))
    (hcost : 4*DC.price (floorPrice ε) (vChoice a p b (DC.length t)) ≤ localCost D t)
    (hp10 : 10 ≤ DC.price (floorPrice ε) (vChoice a p b (DC.length t)))
    (hB : 10 ≤ localCost D t/2)
    (hd : ((DB.slots a p : ℕ):ℝ) * ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ) +
      (Focus.height ε (vChoice a p b (DC.length t)))^3 ≤ localCost D t/2)
    (hk : ((DB.slots a p : ℕ):ℝ) ≤ localCost D t/2)
    (hE : exp (4*b^185+(60000*(a*p)+7)) ≤ exp (localCost D t/2))
    (hL : ((DB.slots a p : ℕ):ℝ) * exp (4*b^185+(60000*(a*p)+7)) +
      exp (2*DC.price (floorPrice ε) (vChoice a p b (DC.length t))) ≤
        exp (localCost D t/2))
    (hgd : ((DB.slots a p : ℕ):ℝ) * ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ) +
      (Focus.height ε (vChoice a p b (DC.length t)))^3 + 1 ≤ fmt D (complexity t) 120 18)
    (hgk : ((DB.slots a p : ℕ):ℝ) ≤ fmt D (complexity t) 8 1) :
    DB.Single D t ε p J f := by
  have ha1 : (1:ℝ) ≤ a := le_trans (by norm_num) ha
  have ha0 : (0:ℝ) < a := lt_of_lt_of_le one_pos ha1
  have hp0 : 0 ≤ p := hlen0.trans hlenp
  have hx0 : 0 ≤ a*p := mul_nonneg ha0.le hp0
  have hpx : p ≤ a*p := le_mul_of_one_le_left hp0 ha1
  have hY100 : (100:ℝ) ≤ Y0 :=
    le_trans (le_trans (by norm_num : (100:ℝ) ≤ 10^2)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) hY0
  obtain ⟨y,hydef⟩ : ∃ y : ℝ, y = Y0 + 5000*(a*p) := ⟨_,rfl⟩
  rw [← hydef] at hb
  have hyY : Y0 ≤ y := by rw [hydef]; linarith only [hx0]
  have hbig : (10:ℝ)^24000 ≤ y := hY0.trans hyY
  have hy26 : (26:ℝ) ≤ y := le_trans (by linarith only [hY100]) hyY
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy26
  have hD := base_big hb0 hb hbig
  have hb1 : 1 ≤ b := DA.Price.one hD
  have hcg := cellGap_nonneg hD
  have hsr1 := sr_one b
  have hsr0 : 0 ≤ DG.Model.sharpRank b := le_trans zero_le_one hsr1
  have he0 : 0 ≤ 60000*(a*p) := mul_nonneg (by norm_num) hx0
  -- the size of the function and the threshold
  have hM1 : 1 ≤ exp (DC.length t) := one_le_exp hlen0
  have href0 : 0 ≤ DB.ref ε := by
    unfold DB.ref DB.slack
    exact mul_nonneg (by linarith only [hε0]) (by linarith only [hε0])
  have href2 : DB.ref ε ≤ 2 := by
    unfold DB.ref DB.slack
    nlinarith only [mul_nonneg hε0.le (sub_nonneg.mpr hε1),hε0,hε1]
  have hK0 : 0 < (exp (DC.length t) + DB.ref ε) * exp (DC.length t) :=
    mul_pos (by linarith only [hM1,href0]) (exp_pos _)
  have hK1 : 1 ≤ (exp (DC.length t) + DB.ref ε) * exp (DC.length t) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hM1,href0]) hM1
  have h4 : (4:ℝ) ≤ exp 2 := by
    have h := twoPow_le_exp 2
    norm_num at h
    exact h
  have hK : (exp (DC.length t) + DB.ref ε) * exp (DC.length t) ≤
      exp (2*DC.length t + 2) := by
    have h1 : exp (DC.length t) + DB.ref ε ≤ exp 2 * exp (DC.length t) :=
      (show exp (DC.length t) + DB.ref ε ≤ 4 * exp (DC.length t) by
        linarith only [href2,hM1]).trans
        (mul_le_mul_of_nonneg_right h4 (exp_pos _).le)
    refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq ?_
    rw [← exp_add,← exp_add]
    congr 1
    ring
  obtain ⟨σ,hσdef⟩ : ∃ σ : ℝ, σ = exp (-300*a*p) /
      ((exp (DC.length t) + DB.ref ε) * exp (DC.length t)) := ⟨_,rfl⟩
  have hσ0 : 0 < σ := by rw [hσdef]; exact div_pos (exp_pos _) hK0
  have hσ1 : σ ≤ 1 := by
    rw [hσdef,div_le_one hK0]
    exact (exp_le_one_iff.mpr (by linarith only [hx0])).trans hK1
  have hσ : σ * ((exp (DC.length t) + DB.ref ε) * exp (DC.length t)) =
      exp (-300*a*p) := by
    rw [hσdef]
    exact div_mul_cancel₀ _ hK0.ne'
  have hσlo : exp (-(300*(a*p) + (2*DC.length t + 2))) ≤ σ := by
    rw [hσdef,le_div_iff₀ hK0]
    refine (mul_le_mul_of_nonneg_left hK (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  -- the standing sizes
  have hS : Sized J b (60000*(a*p)+7) (⌈64*exp (60000*(a*p))⌉₊ + 1) :=
    ⟨hD,by
      rw [hJ]
      exact le_trans (le_trans (by norm_num : ((32:ℕ):ℝ) ≤ 10^2)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) hD,
      by linarith only [he0],nb_le he0⟩
  have hn : 0 < J.n := by rw [hJ]; norm_num
  -- the three conditions of the representation
  have hslots : ((DB.slots a p : ℕ):ℝ) + 1 ≤ exp (2*y) := by
    have hc := Nat.ceil_lt_add_one
      (show (0:ℝ) ≤ 20000*a*p by linarith only [hx0])
    have hy3 : y ≤ exp y := by linarith only [Real.add_one_le_exp y]
    have hsq := pow_le_pow_left₀ hy0 hy3 2
    rw [← exp_nat_mul] at hsq
    push_cast at hsq
    have h5 : 4*y + 2 ≤ y^2 := by nlinarith only [hy26]
    have hslot : ((DB.slots a p : ℕ):ℝ) < 20000*a*p + 1 := hc
    linarith only [hslot,hsq,h5,hx0,hydef,hY100]
  have hρ : DG.Model.sharpRank b * Mesh.slack b ≤ DB.allowance (DB.slots a p) p :=
    rho_ok hb1 hb hy26 (sr_exp hD hb hbig) hslots
      (by linarith only [hpx,hx0,hydef,hY100])
  have hq8 : 8*DG.Model.sharpRank b*exp (60000*(a*p)) ≤
      ((⌈8*DG.Model.sharpRank b*exp (60000*(a*p))⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [Nat.le_ceil (8*DG.Model.sharpRank b*exp (60000*(a*p)))]
  have hn64 : 64*exp (60000*(a*p)) ≤ ((⌈64*exp (60000*(a*p))⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [Nat.le_ceil (64*exp (60000*(a*p)))]
  have hr : 4 * DG.Model.sharpRank b /
        ((⌈8*DG.Model.sharpRank b*exp (60000*(a*p))⌉₊ + 1 : ℕ) : ℝ) +
      16/((⌈64*exp (60000*(a*p))⌉₊ + 1 : ℕ) : ℝ) +
      16/((⌈64*exp (60000*(a*p))⌉₊ + 1 : ℕ) : ℝ) ≤ DB.precision a p :=
    (r_ok (Nat.succ_pos _) hq8 (Nat.succ_pos _) hn64).trans_eq (by
      unfold DB.precision
      congr 1
      ring)
  have hmost : exp (-(b^40)/2) * (16/σ^2)^4 ≤ exp (-2*p) := by
    rw [hb]
    exact most_ok hσ0 hσlo (by linarith only [hlenp,hpx,hx0,hydef,hY100])
  -- the cost of the family and the choice of v
  have heq : 0 ≤ 5 + log (DG.Model.sharpRank b) + 60000*(a*p) := by
    linarith only [Real.log_nonneg hsr1,he0]
  have hfam := fam_ok (Λ := famLog b (a*p) (DC.length t)) (DB.slots a p) hσ0 hσlo
    (by linarith only [hx0,hlen0]) hcg (cellSteps_pos b) (cs_le hcg) hsr0
    (Nat.floor_le hsr0) heq (q_le hsr1 he0) (by linarith only [he0]) hS.tents
    (le_of_eq (by unfold famLog; ring))
  have hΛ1 : 1 ≤ famLog b (a*p) (DC.length t) := by
    unfold famLog
    have hse := mul_nonneg hsr0 heq
    linarith only [hse,hcg,hsr0,hx0,hlen0]
  have hn20 : 20000*(a*p) ≤ ((DB.slots a p : ℕ):ℝ) := by
    unfold DB.slots
    exact (le_of_eq (by ring)).trans (Nat.le_ceil _)
  have hv : 16*p ≤ vChoice a p b (DC.length t) := by
    unfold vChoice
    have h1 := mul_le_mul hn20 hΛ1 zero_le_one (Nat.cast_nonneg (DB.slots a p))
    linarith only [h1,hpx,hp0]
  exact single_of_sizes hS hn (exp_pos _) hf href0 hσ0 hσ1 hσ
    (⌈8*DG.Model.sharpRank b*exp (60000*(a*p))⌉₊ + 1) (Nat.succ_pos _) ha haε le_rfl hv
    hcost hρ hr hmost le_rfl
    (hfam.trans_eq (by
      unfold vChoice
      congr 1
      ring))
    hp10 hB hd hk hE hL hgd hgk

end DX
end FourTerm
