module

public import FourTermBound.DVWarm
public import FourTermBound.DVLate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


variable {p C n d m d₁ u d₀ k₀ : ℕ} {c δ t w : ℝ}

def GroupSize (C : ℕ) (t : ℝ) (d₀ k₀ : ℕ) : Prop :=
  (d₀:ℝ) ≤ fmt C (complexity t) 120 18 ∧ (k₀:ℝ) ≤ fmt C (complexity t) 8 1

/-- All choices of real and integer axes and all admissible group dimensions are covered.
The universal bounds precede selection of the value space or the productive paths. -/
structure Forecast (p C n d : ℕ) (t δ : ℝ) : Prop where
  threshold : (C:ℝ) ≤ B p
  large : 100 ≤ B p
  gapLo : exp (-B p) ≤ gap p
  gapHi : gap p ≤ 1/4
  targetLo : exp (-B p) ≤ t
  density : exp (-((p:ℝ)^2)) ≤ δ*t/8
  pairsLo : C ≤ pairs p
  free : 100*(rank p+n+d+p^2+1) ≤ freeCols p
  joint : 2*(n+d+6) ≤ rank p
  realLo : 6 ≤ realPairs p
  lip : fmt C (complexity t) 160 25 ≤ B p
  warm : ∀ d₁ u : ℕ, d₁ ≤ d → u ≤ d*(2*pairs p+1) →
    (C:ℝ)*(2+vars p n d₁ u+complexity t)^(10^11:ℕ) ≤ B p
  base : ∀ d₁ u : ℕ, d₁ ≤ d → u ≤ d*(2*pairs p+1) →
    (n:ℝ)+d+vars p n d₁ u+log (1/t)+log (1/gap p) ≤ B p
  labels : ∀ d₁ u d₀ k₀ : ℕ, d₁ ≤ d → u ≤ d*(2*pairs p+1) → GroupSize C t d₀ k₀ →
    let r := d₁+(d₀+k₀)
    Nstar d₁ r + 2*n + 2*r*(n+u) + 2 ≤ rank p ∧
    6+(d₁+(d₀+k₀)*(1+n+32+u))^2 ≤ realPairs p ∧ C*d*(1+d₀) ≤ pairs p

structure Later (p : ℕ) (w : ℝ) : Prop where
  budget : B p + log (1/w) ≤ FourTerm.budget p w
  sigma : (B p + log (1/w))^20 ≤ log (1/FourTerm.sigma p)
  ds : returnScale (FourTerm.budget p w) ^ (10^13:ℕ) ≤ E p
  dr : FourTerm.budget p w ^ 200000 ≤ E p
  lower : exp (FourTerm.budget p w ^ 60000) ≤ (modulusLimit (FourTerm.budget p w) : ℝ)
  upper : modulusLimit (FourTerm.budget p w) ^ 8 ≤ T p
  size : E p ^ 2 ≤ P p ∧ P p ≤ E p ^ 4
  rank : P p ^ 1000 ≤ K p
  dm : B p ^ 10 ≤ K p

theorem later (hp : 100 ≤ p) (hw : 0 < w) (hn : w ≤ 1/100)
    (hb : budget p w ≤ B p ^ 120000) : Later p w := by
  have b : 1 ≤ budget p w := by linarith only [B_big hp,budget_ge p w]
  have h := budget_small hp hb b
  refine ⟨budget_width p w,late_sample hp hw hn hb,h,late_lower b h,modulus_lower b,
          modulus_upper hp b h,P_bounds hp,P_K hp,?_⟩
  apply le_trans _ (late_prep hp b h)
  exact (pow_le_pow_left₀ (by linarith only [B_big hp]) (budget_ge p w) _).trans
    (pow_le_pow_right₀ b (by decide : 10 ≤ 30))

theorem group_dims (hp : 100 ≤ p) (hc : C ≤ p) (ht : exp (-(p:ℝ)/2) ≤ t)
    (h : GroupSize C t d₀ k₀) : d₀ ≤ p^140 ∧ k₀ ≤ p^10 := by
  have ha := h.1.trans (fmt_bound hp hc (complexity_lower t) (complexity_upper hp ht) (by decide : 1+120+18 ≤ 140))
  have hb := h.2.trans (fmt_bound hp hc (complexity_lower t) (complexity_upper hp ht) (by decide : 1+8+1 ≤ 10))
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

lemma p_pow_B (hp : 100 ≤ p) {i : ℕ} (hi : i ≤ 10^14) : (p:ℝ)^i ≤ B p :=
  pow_le_pow_right₀ (by linarith only [param_large hp]) hi

lemma warm_base (hp : 100 ≤ p) (hn : n ≤ p^190) (hd : d ≤ p^12) (hm : m ≤ p^700)
    (ht : exp (-(p:ℝ)/2) ≤ t) :
    (n:ℝ)+d+m+log (1/t)+log (1/gap p) ≤ B p := by
  have h₀ : 1 ≤ (p:ℝ) := by linarith only [param_large hp]
  have h₁ : (n:ℝ) ≤ (p:ℝ)^700 := by exact_mod_cast hn.trans (npow hp (by decide : 190 ≤ 700))
  have h₂ : (d:ℝ) ≤ (p:ℝ)^700 := by exact_mod_cast hd.trans (npow hp (by decide : 12 ≤ 700))
  have h₃ : (m:ℝ) ≤ (p:ℝ)^700 := by exact_mod_cast hm
  have h₄ := (le_log_iff_exp_le ((exp_pos _).trans_le ht)).mpr ht
  have h₅ := log_le_sub_one_of_pos (show 0 < (p:ℝ)^20 by positivity)
  have h₆ := pow_le_pow_right₀ h₀ (by decide : 20 ≤ 700)
  have h₇ := le_self_pow₀ h₀ (by decide : (700:ℕ) ≠ 0)
  apply le_trans _ (p_pow_B hp (by decide : 701 ≤ 10^14))
  rw [one_div,log_inv,gap,one_div,inv_inv,show (701:ℕ) = 700+1 from rfl,pow_succ (p:ℝ) 700]
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,
    mul_le_mul_of_nonneg_left (param_large hp) (by positivity : 0 ≤ (p:ℝ)^700)]

theorem Large.forecast (h : Large p C c δ) (hn : n ≤ p^190) (hd : d ≤ p^12)
    (ht : exp (-(p:ℝ)/2) ≤ t) : Forecast p C n d t δ := by
  have hp := h.large
  have h₁ : (p:ℝ) ≤ B p := p_le_B hp
  have hl := complexity_lower t
  have hu := complexity_upper hp ht
  have hz : p ≤ p^160 := le_self_pow₀ (by omega) (by decide)
  refine ⟨(Nat.cast_le.mpr h.constant).trans h₁,B_big hp,(gap_exp hp).1,(gap_exp hp).2,
    (exp_monotone (by linarith only [h₁,param_large hp] : -B p ≤ -(p:ℝ)/2)).trans ht,
    h.allowance ht,h.constant.trans hz,dq_one hp hn hd,dq_two hp hn hd,?_,?_,?_,?_,?_⟩
  · exact le_trans (by omega : 6 ≤ p) (le_self_pow₀ (by omega) (by decide : (680:ℕ) ≠ 0))
  · exact (fmt_bound hp h.constant hl hu (by decide : 1+160+25 ≤ 190)).trans
      (p_pow_B hp (by decide))
  · intro d₁ u h₁ hu'
    exact warm_growth hp h.constant
      (vars_bound hp hn (h₁.trans hd) (actual hp hd hu')) hl hu
  · intro d₁ u h₁ hu'
    exact warm_base hp hn hd (vars_bound hp hn (h₁.trans hd) (actual hp hd hu')) ht
  · intro d₁ u d₀ k₀ hd' hu' hg
    obtain ⟨ha,hb⟩ := group_dims hp h.constant ht hg
    have he := hd'.trans hd
    have hr := r_bound hp he ha hb
    have hm := actual hp hd hu'
    exact ⟨dq_three h.threshold hn he hm hr,dt_real hp hn hm he hr,dj_pairs hp hd ha h.constant⟩

end FourTerm
