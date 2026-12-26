module

public import FourTermBound.DVXBudgetA

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
set_option exponentiation.threshold 30000

open Grid
namespace DX
open DG DG.Pairing DC DI.Sample DB CZ ShiftRoth

/-- The floor of `b^40`. -/
def bigY : ℝ := 10^24000

lemma bigY_le : (10:ℝ)^24000 ≤ bigY := le_of_eq rfl

/- Without this, Lean evaluates the power when it meets a statement such as
`0 < v1 R H eps` and runs out of recursion depth. -/
attribute [irreducible] bigY

/-- The parameter `a` of `DB.Single`. -/
def aOf (ε : ℝ) : ℝ := max (10^6) (1/ε)

/-- A natural number above Astra's `charge`. -/
def pOf (R H : ℝ) : ℝ := (⌈DC.charge R H⌉₊ : ℝ)

/-- `b^40` is at most `y1 * L^8 * log (2L)`. -/
def y1 (R H ε : ℝ) : ℝ := bigY + 1250 * aOf ε * pOf R H

/-- The chosen `v` is at most `v1 * L^40 * log (2L)^6`. -/
def v1 (R H ε : ℝ) : ℝ := 10 * cLam * (y1 R H ε)^5 * (log (y1 R H ε) + 9)

/-- The factor of `Focus.height`. -/
def phi (ε : ℝ) : ℝ := CZ.factor (2*copiesCount (DB.slack ε))

def c2 : ℝ := 5*(2*10^544 + 64)

def c3 (R H ε : ℝ) : ℝ := floorPrice ε * (v1 R H ε)^4 * (log (2*v1 R H ε) + 46)

/-- The size of `D` from which `DB.SingleInput` is proved. -/
def bigD (R H ε : ℝ) : ℝ :=
  (c2*(y1 R H ε)^4 + (phi ε)^3*(v1 R H ε)^3 + 1) + (5000*aOf ε*pOf R H + 1) +
    29*(y1 R H ε)^5 + (4*c3 R H ε + 2)

lemma fmt_eq (D : ℕ) (L : ℝ) (a b : ℕ) : fmt D L a b = (D:ℝ) * L^a * log (2*L)^b := rfl

lemma height_eq (ε v : ℝ) : Focus.height ε v = phi ε * v := rfl

lemma pOf_nonneg (R H : ℝ) : 0 ≤ pOf R H := Nat.cast_nonneg _

lemma c2_nonneg : 0 ≤ c2 := by
  unfold c2
  positivity

lemma cLam_one : 1 ≤ cLam := by
  unfold cLam
  have h1 : (1:ℝ) ≤ 10^567 := one_le_pow₀ (by norm_num)
  have h2 : (0:ℝ) ≤ 10^544 := by positivity
  linarith only [h1,h2]

lemma phi_one {ε : ℝ} (hε : 0 < ε) : 1 ≤ phi ε := by
  unfold phi CZ.factor
  have hc : 0 < copiesCount (DB.slack ε) := by
    unfold copiesCount DB.slack
    exact Nat.ceil_pos.mpr (div_pos (by norm_num) (pow_pos (div_pos hε (by norm_num)) 2))
  have hm : (1:ℝ) ≤ ((2*copiesCount (DB.slack ε) : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 2*copiesCount (DB.slack ε) by omega)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm)

lemma v1_one {R H ε : ℝ} (hY : 1 ≤ y1 R H ε) : 1 ≤ v1 R H ε := by
  unfold v1
  have h1 : (1:ℝ) ≤ 10*cLam := by linarith only [cLam_one]
  have h2 : 1 ≤ (y1 R H ε)^5 := one_le_pow₀ hY
  have h3 : 1 ≤ log (y1 R H ε) + 9 := by linarith only [Real.log_nonneg hY]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

/-- The horizontal budget of a probe is at most half of the local cost. -/
lemma cost_half {Dr Lc ℓ : ℝ} (hD1 : 1 ≤ Dr) (hL : 2 ≤ Lc) (hl0 : 0 ≤ ℓ) (hlL : ℓ ≤ Lc) :
    Dr*(Lc^120*ℓ^18) ≤ (Dr*(2+Lc))^225/2 := by
  have hL0 : 0 ≤ Lc := by linarith only [hL]
  have hD0 : 0 ≤ Dr := le_trans zero_le_one hD1
  have h1 : Lc^120*ℓ^18 ≤ Lc^138 := by
    have e : Lc^138 = Lc^120*Lc^18 := pow_add Lc 120 18
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hlL 18) (pow_nonneg hL0 _)
  have h2 : 2*Lc^138 ≤ (2+Lc)^225 := by
    have h3 : (2+Lc)^139 ≤ (2+Lc)^225 :=
      pow_le_pow_right₀ (by linarith only [hL]) (by norm_num)
    have h4 : 2*Lc^138 ≤ (2+Lc)*(2+Lc)^138 :=
      mul_le_mul (by linarith only [hL]) (pow_le_pow_left₀ hL0 (by linarith only []) 138)
        (pow_nonneg hL0 _) (by linarith only [hL])
    exact (h4.trans_eq (pow_succ' (2+Lc) 138).symm).trans h3
  have h5 : Dr ≤ Dr^225 := le_self_pow₀ hD1 (by norm_num)
  have h6 : Dr*(Lc^120*ℓ^18)*2 ≤ Dr*(2+Lc)^225 := by
    have h7 : 2*(Lc^120*ℓ^18) ≤ (2+Lc)^225 :=
      (show 2*(Lc^120*ℓ^18) ≤ 2*Lc^138 by linarith only [h1]).trans h2
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h7 hD0)
  rw [mul_pow,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact h6.trans (mul_le_mul_of_nonneg_right h5 (pow_nonneg (by linarith only [hL0]) _))

lemma cost_185 {Dr Lc : ℝ} (hD1 : 1 ≤ Dr) (hL : 2 ≤ Lc) :
    Dr*Lc^185 ≤ (Dr*(2+Lc))^225 := by
  have hL0 : 0 ≤ Lc := by linarith only [hL]
  have h1 : Lc^185 ≤ (2+Lc)^185 := pow_le_pow_left₀ hL0 (by linarith only []) 185
  have h2 : (2+Lc)^185 ≤ (2+Lc)^225 :=
    pow_le_pow_right₀ (by linarith only [hL]) (by norm_num)
  have h5 : Dr ≤ Dr^225 := le_self_pow₀ hD1 (by norm_num)
  rw [mul_pow]
  exact mul_le_mul h5 (h1.trans h2) (pow_nonneg hL0 _)
    (pow_nonneg (le_trans zero_le_one hD1) _)

lemma exp_two {u w B : ℝ} (hu : u + 1 ≤ B) (hw : w + 1 ≤ B) : exp u + exp w ≤ exp B := by
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have hu' : exp u ≤ exp (B - 1) := exp_le_exp.mpr (by linarith only [hu])
  have hw' : exp w ≤ exp (B - 1) := exp_le_exp.mpr (by linarith only [hw])
  have e : exp B = exp 1 * exp (B - 1) := by
    rw [← exp_add]
    congr 1
    ring
  rw [e]
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (B-1)).le
  linarith only [hu',hw',h3]

/-- `DB.SingleInput` for every `D` above an explicit constant depending on
`R`, `H` and `ε`. -/
theorem single_input {D : ℕ} {R H ε : ℝ} (hH : 2 ≤ H) (hR : 4 ≤ R) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1/4) (hD : bigD R H ε ≤ (D:ℝ)) : DB.SingleInput D R H ε := by
  intro J N hJ _ t _ _ f hf
  -- the complexity, its logarithm and the two budgets
  have hLc : 2 ≤ complexity t := complexity_lower t
  obtain ⟨hl1,hlL,hLl,hLL⟩ := log_facts hLc
  have hLc1 : 1 ≤ complexity t := le_trans (by norm_num) hLc
  have hLc0 : 0 ≤ complexity t := le_trans zero_le_one hLc1
  have hl0 : 0 ≤ log (2*complexity t) := le_trans zero_le_one hl1
  obtain ⟨w,hwdef⟩ : ∃ w : ℝ, w = complexity t^8 * log (2*complexity t) := ⟨_,rfl⟩
  obtain ⟨G,hGdef⟩ : ∃ G : ℝ, G = complexity t^120 * log (2*complexity t)^18 := ⟨_,rfl⟩
  obtain ⟨LC,hLCdef⟩ : ∃ LC : ℝ, LC = localCost D t := ⟨_,rfl⟩
  have hw1 : 1 ≤ w := by rw [hwdef]; exact w_one hLc1 hl1
  have hw0 : 0 ≤ w := le_trans zero_le_one hw1
  have hw4 : w^4 ≤ G := by rw [hwdef,hGdef]; exact w_pow4 hLc1 hl1
  have hw5 : w^5 ≤ G := by rw [hwdef,hGdef]; exact w_pow5 hLc1 hl1
  have hcube : (w^5 * log (2*complexity t))^3 = G := by
    rw [hwdef,hGdef]
    exact w_cube _ _
  have hw46 : w^5 * log (2*complexity t) ≤ complexity t^46 := by
    rw [hwdef]
    exact w_46 hLc1 hl0 hlL
  have hG1 : 1 ≤ G := le_trans (one_le_pow₀ hw1) hw4
  have hG0 : 0 ≤ G := le_trans zero_le_one hG1
  have hwG : w ≤ G := (le_self_pow₀ hw1 (by norm_num)).trans hw4
  have hG10 : 10 ≤ G := by
    rw [hGdef]
    have h1 : (10:ℝ) ≤ 2^4 := by norm_num
    have h2 : (2:ℝ)^4 ≤ 2^120 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : (2:ℝ)^120 ≤ complexity t^120 := pow_le_pow_left₀ (by norm_num) hLc 120
    exact (h1.trans (h2.trans h3)).trans
      (le_mul_of_one_le_right (pow_nonneg hLc0 _) (one_le_pow₀ hl1))
  -- the fee
  have hen := DC.enough hH hR (le_max_left 100 ⌈DC.charge R H⌉₊)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 100 ⌈DC.charge R H⌉₊))) t
  have hp10 : 10 ≤ DC.fee R H t := hen.price_low
  have hlenp : DC.length t ≤ DC.fee R H t := hen.length
  have hlen0 : 0 ≤ DC.length t := le_trans (by norm_num) (DC.length_large t)
  have hpw : 4*DC.fee R H t ≤ pOf R H * w := by
    have h := DC.price_fmt hH hLc hR (Nat.le_ceil (DC.charge R H))
    rw [fmt_eq,pow_one,mul_assoc] at h
    rw [hwdef]
    exact h
  -- a, y and b
  have ha : (10:ℝ)^6 ≤ aOf ε := le_max_left _ _
  have ha1 : (1:ℝ) ≤ aOf ε := le_trans (one_le_pow₀ (by norm_num)) ha
  have ha0 : (0:ℝ) ≤ aOf ε := le_trans zero_le_one ha1
  have haε : 1 ≤ aOf ε * ε := by
    have h1 : 1/ε ≤ aOf ε := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hε0.le
    rwa [one_div_mul_cancel hε0.ne'] at h2
  have hp0 : 0 ≤ DC.fee R H t := le_trans (by norm_num) hp10
  have hx0 : 0 ≤ aOf ε * DC.fee R H t := mul_nonneg ha0 hp0
  have hpx : DC.fee R H t ≤ aOf ε * DC.fee R H t := le_mul_of_one_le_left hp0 ha1
  have hbY : (10:ℝ)^24000 ≤ bigY := bigY_le
  have hbY1 : 1 ≤ bigY := le_trans (one_le_pow₀ (by norm_num)) hbY
  obtain ⟨y,hydef⟩ : ∃ y : ℝ, y = bigY + 5000*(aOf ε * DC.fee R H t) := ⟨_,rfl⟩
  have hyY : bigY ≤ y := by rw [hydef]; linarith only [hx0]
  have hbig : (10:ℝ)^24000 ≤ y := hbY.trans hyY
  have hy1 : 1 ≤ y := hbY1.trans hyY
  have hy0 : 0 ≤ y := le_trans zero_le_one hy1
  have hxy : 5000*(aOf ε * DC.fee R H t) ≤ y := by rw [hydef]; linarith only [hbY1]
  obtain ⟨b,hb0,hb⟩ := root40 hy0
  have hD600 := base_big hb0 hb hbig
  have hb1 : 1 ≤ b := DA.Price.one hD600
  have hleny : DC.length t ≤ y := by linarith only [hlenp,hpx,hxy,hx0]
  have hY1 : 1 ≤ y1 R H ε := by
    unfold y1
    have h1 : 0 ≤ 1250 * aOf ε * pOf R H :=
      mul_nonneg (mul_nonneg (by norm_num) ha0) (pOf_nonneg R H)
    linarith only [h1,hbY1]
  have hY0' : 0 ≤ y1 R H ε := le_trans zero_le_one hY1
  have hyw : y ≤ y1 R H ε * w := y_le (le_trans zero_le_one hbY1) ha0 hpw hw1 hydef
  have hly : log y ≤ (log (y1 R H ε) + 9) * log (2*complexity t) :=
    logy_le hy1 hY1 (by rw [← hwdef]; exact hyw) hLc1 hl1 hLl
  have hly0 : 0 ≤ log y := Real.log_nonneg hy1
  -- the chosen v and the number of slots
  obtain ⟨v,hvdef⟩ : ∃ v : ℝ, v = vChoice (aOf ε) (DC.fee R H t) b (DC.length t) := ⟨_,rfl⟩
  obtain ⟨n,hndef⟩ : ∃ n : ℝ, n = ((DB.slots (aOf ε) (DC.fee R H t) : ℕ) : ℝ) := ⟨_,rfl⟩
  have hn5 : n ≤ 5*y := by rw [hndef]; exact slots_le hx0 hxy hy1
  have hvle : v ≤ 10*cLam*(y^5*log y) := by
    rw [hvdef]
    exact v_le hD600 hb hbig hx0 hxy hleny
  have hvlow : 40000*(aOf ε * DC.fee R H t) ≤ v := by
    rw [hvdef]
    exact v_low hD600 hx0 hlen0
  have hv4' : 4 ≤ v := by linarith only [hvlow,hpx,hp10]
  have hv0 : 0 ≤ v := le_trans (by norm_num) hv4'
  have hV1 := v1_one hY1
  have hV0 : 0 ≤ v1 R H ε := le_trans zero_le_one hV1
  have hv1le : v ≤ v1 R H ε * (w^5 * log (2*complexity t)) := by
    have h5 := pow_le_pow_left₀ hy0 hyw 5
    have h6 := mul_le_mul h5 hly hly0 (pow_nonneg (mul_nonneg hY0' hw0) 5)
    have h7 := mul_le_mul_of_nonneg_left h6
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) cLam_nonneg)
    refine hvle.trans (h7.trans_eq ?_)
    unfold v1
    ring
  -- the constants against D
  have hΦ1 := phi_one hε0
  have hΦ0 : 0 ≤ phi ε := le_trans zero_le_one hΦ1
  have hfP : floorPrice ε = 10^8*(phi ε)^5 := rfl
  have hfP10 : 10 ≤ floorPrice ε := by
    rw [hfP]
    have h1 : (10:ℝ) ≤ 10^8 := by norm_num
    exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hΦ1))
  have hfP0 : 0 ≤ floorPrice ε := le_trans (by norm_num) hfP10
  have hlV0 : 0 ≤ log (2*v1 R H ε) := Real.log_nonneg (by linarith only [hV1])
  have hc30 : 0 ≤ c3 R H ε := by
    unfold c3
    exact mul_nonneg (mul_nonneg hfP0 (pow_nonneg hV0 4)) (by linarith only [hlV0])
  have ht1 : 0 ≤ c2*(y1 R H ε)^4 := mul_nonneg c2_nonneg (pow_nonneg hY0' 4)
  have ht2 : 0 ≤ (phi ε)^3*(v1 R H ε)^3 := mul_nonneg (pow_nonneg hΦ0 3) (pow_nonneg hV0 3)
  have ht3 : 0 ≤ 5000*aOf ε*pOf R H :=
    mul_nonneg (mul_nonneg (by norm_num) ha0) (pOf_nonneg R H)
  have ht4 : 0 ≤ (y1 R H ε)^5 := pow_nonneg hY0' 5
  unfold bigD at hD
  have hT1 : c2*(y1 R H ε)^4 + (phi ε)^3*(v1 R H ε)^3 + 1 ≤ (D:ℝ) := by
    linarith only [hD,ht1,ht2,ht3,ht4,hc30]
  have hT2 : 5000*aOf ε*pOf R H + 1 ≤ (D:ℝ) := by
    linarith only [hD,ht1,ht2,ht3,ht4,hc30]
  have hT3 : 29*(y1 R H ε)^5 ≤ (D:ℝ) := by
    linarith only [hD,ht1,ht2,ht3,ht4,hc30]
  have hT4 : 4*c3 R H ε + 2 ≤ (D:ℝ) := by
    linarith only [hD,ht1,ht2,ht3,ht4,hc30]
  have hDr1 : (1:ℝ) ≤ D := by linarith only [hT1,ht1,ht2]
  have hDr0 : (0:ℝ) ≤ D := le_trans zero_le_one hDr1
  have hLC1 : (D:ℝ)*G ≤ LC/2 := by
    rw [hLCdef,hGdef]
    exact cost_half hDr1 hLc hl0 hlL
  have hLC2 : (D:ℝ)*complexity t^185 ≤ LC := by
    rw [hLCdef]
    exact cost_185 hDr1 hLc
  -- the horizontal budget
  have hsr0 : 0 ≤ DG.Model.sharpRank b := le_trans zero_le_one (sr_one b)
  have hsr : DG.Model.sharpRank b ≤ 10^544*y^3 := by
    have h := sharpRank_le hD600
    have e3 : b^120 = (b^40)^3 := by ring
    rwa [e3,hb] at h
  have hy3 : 1 ≤ y^3 := one_le_pow₀ hy1
  have hdd : ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ) ≤ (2*10^544 + 64)*y^3 := by
    rw [hJ.dim]
    push_cast
    linarith only [Nat.floor_le hsr0,hsr,hy3]
  have hndd : n * ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ) ≤
      c2 * (y1 R H ε)^4 * G := by
    have h1 : n * ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ) ≤
        (5*y) * ((2*10^544 + 64)*y^3) :=
      mul_le_mul hn5 hdd (Nat.cast_nonneg _) (by linarith only [hy0])
    have h2 : (5*y) * ((2*10^544 + 64)*y^3) = c2 * y^4 := by
      unfold c2
      ring
    have h3 : y^4 ≤ (y1 R H ε * w)^4 := pow_le_pow_left₀ hy0 hyw 4
    have h4 : (y1 R H ε * w)^4 = (y1 R H ε)^4 * w^4 := mul_pow _ _ _
    have h5 : (y1 R H ε)^4 * w^4 ≤ (y1 R H ε)^4 * G :=
      mul_le_mul_of_nonneg_left hw4 (pow_nonneg hY0' 4)
    calc n * ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ)
        ≤ (5*y) * ((2*10^544 + 64)*y^3) := h1
      _ = c2 * y^4 := h2
      _ ≤ c2 * ((y1 R H ε)^4 * G) :=
          mul_le_mul_of_nonneg_left (h3.trans (h4.trans_le h5)) c2_nonneg
      _ = c2 * (y1 R H ε)^4 * G := by ring
  have hΦv : (phi ε * v)^3 ≤ (phi ε)^3 * (v1 R H ε)^3 * G := by
    have h1 : phi ε * v ≤ phi ε * (v1 R H ε * (w^5 * log (2*complexity t))) :=
      mul_le_mul_of_nonneg_left hv1le hΦ0
    have h2 := pow_le_pow_left₀ (mul_nonneg hΦ0 hv0) h1 3
    refine h2.trans_eq ?_
    rw [mul_pow,mul_pow,hcube]
    ring
  have hgd' : n * ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ) + (phi ε * v)^3 + 1 ≤
      (D:ℝ)*G := by
    have h := mul_le_mul_of_nonneg_right hT1 hG0
    linarith only [hndd,hΦv,hG1,h]
  have hnw : n ≤ (D:ℝ)*w := by
    have hc := Nat.ceil_lt_add_one
      (show (0:ℝ) ≤ 20000*aOf ε*DC.fee R H t by linarith only [hx0])
    have hslot : n < 20000*aOf ε*DC.fee R H t + 1 := by
      rw [hndef]
      exact hc
    have h1 := mul_le_mul_of_nonneg_left hpw ha0
    have h2 := mul_le_mul_of_nonneg_right hT2 hw0
    linarith only [hslot,h1,h2,hw1]
  -- the exponent of the tests
  have hb185 : b^185 ≤ y^5 := by
    have h1 : b^185 ≤ b^200 := pow_le_pow_right₀ hb1 (by norm_num)
    have e : b^200 = (b^40)^5 := by ring
    rwa [e,hb] at h1
  have hyy5 : y ≤ y^5 := le_self_pow₀ hy1 (by norm_num)
  have hy5G : y^5 ≤ (y1 R H ε)^5 * G := by
    have h1 := pow_le_pow_left₀ hy0 hyw 5
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hw5 ht4)
  have h29 : 29*y^5 ≤ LC/2 := by
    have h1 := mul_le_mul_of_nonneg_right hT3 hG0
    linarith only [hy5G,h1,hLC1]
  have hA : 4*b^185 + (60000*(aOf ε * DC.fee R H t) + 7) ≤ 23*y^5 := by
    linarith only [hb185,hxy,hy1,hyy5]
  have hnexp : n ≤ exp n := by linarith only [Real.add_one_le_exp n]
  have hnA : n * exp (4*b^185 + (60000*(aOf ε * DC.fee R H t) + 7)) ≤
      exp (n + (4*b^185 + (60000*(aOf ε * DC.fee R H t) + 7))) := by
    rw [Real.exp_add n]
    exact mul_le_mul_of_nonneg_right hnexp (exp_pos _).le
  -- the price
  have hvL : v ≤ v1 R H ε * complexity t^46 :=
    hv1le.trans (mul_le_mul_of_nonneg_left hw46 hV0)
  have hv4 : v^4 ≤ (v1 R H ε)^4 * complexity t^184 := by
    have h1 := pow_le_pow_left₀ hv0 hvL 4
    rw [mul_pow,← pow_mul] at h1
    exact h1
  have hlogv : log (2*v) ≤ (log (2*v1 R H ε) + 46) * complexity t := by
    have h1 : 2*v ≤ (2*v1 R H ε) * complexity t^46 := by linarith only [hvL]
    have h2 := Real.log_le_log (by linarith only [hv4']) h1
    have hpos1 : 0 < 2*v1 R H ε := by linarith only [hV1]
    have hpos2 : 0 < complexity t^46 := pow_pos (by linarith only [hLc]) 46
    rw [Real.log_mul hpos1.ne' hpos2.ne',Real.log_pow] at h2
    push_cast at h2
    have h3 : log (2*v1 R H ε) ≤ log (2*v1 R H ε) * complexity t :=
      le_mul_of_one_le_right hlV0 hLc1
    linarith only [h2,h3,hLL]
  have hlog1 : 1 ≤ log (2*v) :=
    (Real.le_log_iff_exp_le (by linarith only [hv4'])).mpr
      (exp_one_le_four.trans (by linarith only [hv4']))
  have hlogv0 : 0 ≤ log (2*v) := le_trans zero_le_one hlog1
  have hpr : floorPrice ε * v^4 * log (2*v) ≤ c3 R H ε * complexity t^185 := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hv4 hfP0) hlogv hlogv0
      (mul_nonneg hfP0 (mul_nonneg (pow_nonneg hV0 4) (pow_nonneg hLc0 184)))
    refine h1.trans_eq ?_
    unfold c3
    ring
  have hL185 : 1 ≤ complexity t^185 := one_le_pow₀ hLc1
  have hprLC : 4*(floorPrice ε * v^4 * log (2*v)) + 2 ≤ LC := by
    have h1 := mul_le_mul_of_nonneg_right hT4 (le_trans zero_le_one hL185)
    linarith only [hpr,h1,hLC2,hL185]
  have hpr10 : 10 ≤ floorPrice ε * v^4 * log (2*v) := by
    have hv41 : 1 ≤ v^4 := one_le_pow₀ (by linarith only [hv4'])
    have h1 : floorPrice ε ≤ floorPrice ε * v^4 := le_mul_of_one_le_right hfP0 hv41
    have h2 : floorPrice ε * v^4 ≤ floorPrice ε * v^4 * log (2*v) :=
      le_mul_of_one_le_right (mul_nonneg hfP0 (le_trans zero_le_one hv41)) hlog1
    linarith only [hfP10,h1,h2]
  have hy5pos : 0 ≤ y^5 := pow_nonneg hy0 5
  -- the nine conditions
  refine single_of_budget hJ.dim hε0 hε1 hf hlen0 hlenp ha haε hb0 hbY (hb.trans hydef)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← hvdef,← hLCdef]
    show 4*(floorPrice ε * v^4 * log (2*v)) ≤ LC
    linarith only [hprLC]
  · rw [← hvdef]
    exact hpr10
  · rw [← hLCdef]
    linarith only [hG10,hLC1,mul_le_mul_of_nonneg_right hDr1 hG0]
  · rw [← hvdef,← hndef,← hLCdef]
    show n * ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ) + (phi ε * v)^3 ≤ LC/2
    linarith only [hgd',hLC1]
  · rw [← hndef,← hLCdef]
    linarith only [hnw,hLC1,mul_le_mul_of_nonneg_left hwG hDr0]
  · rw [← hLCdef]
    exact exp_le_exp.mpr (by linarith only [hA,h29,hy5pos])
  · rw [← hvdef,← hndef,← hLCdef]
    show n * exp (4*b^185 + (60000*(aOf ε * DC.fee R H t) + 7)) +
      exp (2*(floorPrice ε * v^4 * log (2*v))) ≤ exp (LC/2)
    exact (add_le_add hnA le_rfl).trans
      (exp_two (by linarith only [hn5,hA,h29,hyy5,hy1]) (by linarith only [hprLC]))
  · rw [← hvdef,← hndef,fmt_eq]
    have e : (D:ℝ) * complexity t^120 * log (2*complexity t)^18 = (D:ℝ)*G := by
      rw [hGdef]
      ring
    rw [e]
    exact hgd'
  · rw [← hndef,fmt_eq,pow_one]
    have e : (D:ℝ) * complexity t^8 * log (2*complexity t) = (D:ℝ)*w := by
      rw [hwdef]
      ring
    rw [e]
    exact hnw

end DX
end FourTerm
