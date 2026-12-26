module

public import FourTermBound.DVCutScales
public import FourTermBound.DVDJ
public import FourTermBound.DVStrideCost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

attribute [local irreducible] K E B P
variable {p C d m : ℕ} {w t δ : ℝ} {I : Box} {f : Pt I.n → ℝ} {U : Fiber I d}

lemma Call.dimension (h : Call p C δ w t I f U) : (I.n:ℝ) ≤ B p := by
  have h₀ := h.forecast.base 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have h₁ : 0 ≤ log (1/t) := log_nonneg ((le_div_iff₀ h.target).mpr (by simpa using h.below))
  have h₂ : 0 < gap p := (exp_pos _).trans_le h.forecast.gapLo
  have h₃ : 0 ≤ log (1/gap p) := log_nonneg
    ((le_div_iff₀ h₂).mpr (by linarith only [h.forecast.gapHi]))
  linarith only [h₀,h₁,h₃,Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) (vars p I.n 0 0)]

lemma Call.power_P (h : Call p C δ w t I f U) {j : ℕ} (hj : j ≤ 10^25) :
    B p ^ j ≤ P p := by
  have hb : 1 ≤ B p := by linarith only [h.forecast.large]
  have he : 1 ≤ E p := by rw [E]; exact one_le_pow₀ hb
  have hz : B p ^ j ≤ E p := by rw [E]; exact pow_le_pow_right₀ hb hj
  exact hz.trans ((le_self_pow₀ he (by decide : (2:ℕ) ≠ 0)).trans h.late.size.1)

lemma Call.B_P (h : Call p C δ w t I f U) : B p ≤ P p := by
  simpa only [pow_one] using h.power_P (by decide : 1 ≤ 10^25)

lemma Call.high_P (h : Call p C δ w t I f U) : 1000 ≤ P p := by
  apply le_trans _ (h.power_P (by decide : 2 ≤ 10^25))
  nlinarith only [h.forecast.large]

lemma Call.radius (h : Call p C δ w t I f U) :
    2*cutScale (P p) ≤ localRadius (B p) := by
  apply le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1])
    (show 0 ≤ cutScale (P p) from (exp_pos _).le))
  rw [cutScale,localRadius,← exp_add]
  apply exp_monotone
  have hs := power_step (h.forecast.large.trans h.B_P) (by decide : 1 < 20)
  rw [pow_one] at hs
  linarith only [hs,h.high_P,h.power_P (by decide : 105000 ≤ 10^25)]

lemma Call.raw_T (h : Call p C δ w t I f U) : (T p:ℝ)^1000 ≤ rawCap (P p) := by
  have ht : 0 < (T p:ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
  rw [rawCap,← log_le_iff_le_exp (by positivity),Real.log_pow,← P]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [h.high_P]

lemma Call.log_side (h : Call p C δ w t I f U) (i : Fin I.n) :
    P p^30 < log (I.H i) := by
  have hy : 1 < P p := by linarith only [h.high_P]
  have hk : 1 ≤ K p := (one_le_pow₀ hy.le).trans h.late.rank
  exact (pow_lt_pow_right₀ hy (by decide : 30 < 1000)).trans_le
    (h.late.rank.trans ((le_self_pow₀ hk (by decide : (10:ℕ) ≠ 0)).trans (h.long i)))

lemma Call.side (h : Call p C δ w t I f U) (hm : 0 < m) (hl : log m ≤ B p^250) :
    ∀ i, m ≤ I.H i := by
  intro i
  have he := h.log_side i
  have hu := le_self_pow₀ (show 1 ≤ P p by linarith only [h.high_P]) (by decide : (30:ℕ) ≠ 0)
  have ha := (log_le_log_iff (by exact_mod_cast hm : (0:ℝ) < m) (by exact_mod_cast I.pos i)).mp
    (hl.trans ((h.power_P (by decide)).trans (hu.trans he.le)))
  exact_mod_cast ha

lemma Call.volume (h : Call p C δ w t I f U) : P p^30 < I.volume := by
  rw [Box.volume_sum]
  apply lt_of_lt_of_le (h.log_side ⟨0,h.dim⟩)
  refine single_le_sum (f := fun i => log (I.H i:ℝ)) ?_ (mem_univ _)
  intro i _
  exact log_nonneg (by exact_mod_cast I.pos i)

lemma Call.stride_loss (h : Call p C δ w t I f U) (hm : 0 < m) (hl : log m ≤ B p^250) :
    I.n * log (2*(m:ℝ)) ≤ P p^23 := by
  have hy := h.forecast.large.trans h.B_P
  have hu : 1 ≤ P p := by linarith only [hy]
  have hl' : log (2*(m:ℝ)) ≤ 2 * P p := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith only [hl,h.power_P (by decide : 250 ≤ 10^25),hu,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_trans (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _))
  have he := mul_le_mul_of_nonneg_right (h.dimension.trans h.B_P) (show 0 ≤ 2 * P p by linarith only [hu])
  linarith only [he,sq_nonneg (P p),power_step hy (by decide : 2 < 23)]

lemma cut_dims {n d k u j : ℕ} {x y : ℝ} (hx : 100 ≤ x) (hy : 100*x ≤ y)
    (hn : (n:ℝ) ≤ x) (hd : (d:ℝ) ≤ x) (hk : (k:ℝ) ≤ x) (hu : (u:ℝ) ≤ x)
    (hj : j ≤ n+d) : ((n+d:ℕ):ℝ) ≤ y^2 ∧ ((j+k*u:ℕ):ℝ) ≤ y^2 := by
  have h₁ : (j:ℝ) ≤ (n:ℝ)+d := by exact_mod_cast hj
  have h₂ := mul_le_mul hk hu (Nat.cast_nonneg _) (by linarith only [hx])
  have h₃ := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ 100*x) hy 2
  push_cast
  constructor <;> nlinarith only [h₁,h₂,h₃,hn,hd,hx]

lemma Call.P_scale (h : Call p C δ w t I f U) : 100 * B p ≤ P p := by
  have hs := power_step h.forecast.large (by decide : 1 < 2)
  rw [pow_one] at hs
  exact hs.trans (h.power_P (by decide))

end FourTerm
