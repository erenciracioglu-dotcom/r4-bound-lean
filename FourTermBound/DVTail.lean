module

public import FourTermBound.DVRun

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


def root (N : ℕ) : ℝ :=
  log (N : ℝ) ^ (1 / (10:ℝ)^44 : ℝ)

lemma root_nonneg (N : ℕ) : 0 ≤ root N :=
  rpow_nonneg (log_natCast_nonneg _) _

lemma root_pow (N : ℕ) : root N ^ J = log N := by
  unfold root
  rw [← rpow_mul_natCast (log_natCast_nonneg N)]
  have e : (J : ℝ) = (10:ℝ)^44 := by rw [J, Nat.cast_pow, Nat.cast_ofNat]
  rw [e,one_div,inv_mul_cancel₀ (by positivity),rpow_one]

lemma choose (q N : ℕ) (hle : ⌈exp ((q:ℝ)^J)⌉₊ ≤ N) :
    0 < N ∧ q ≤ ⌊root N⌋₊ ∧ (⌊root N⌋₊ : ℝ)^J ≤ log N := by
  have h : exp ((q:ℝ)^J) ≤ (N:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
  have hn : 0 < (N:ℝ) := (exp_pos _).trans_le h
  refine ⟨by exact_mod_cast hn, Nat.le_floor ?_, ?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : J ≠ 0) (root_nonneg N)
    rw [root_pow]
    exact (le_log_iff_exp_le hn).mpr h
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (root_nonneg N)) J).trans
      (root_pow N).le

theorem asymptotic {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4)
    (adv : ∃ p₀ : ℕ, ∀ p ≥ p₀, Improvement p c) : Claim := by
  obtain ⟨q,hq⟩ := ready_from hc hc'
  obtain ⟨q',hq'⟩ := adv
  refine ⟨1/16,by norm_num,⌈exp ((↑(max q q'):ℝ)^J)⌉₊,?_⟩
  intro N hN
  let p := ⌊root N⌋₊
  obtain ⟨hn,hp,hs⟩ := choose (max q q') N hN
  have hr := hq p ((le_max_left _ _).trans hp)
  have ha := hq' p ((le_max_right _ _).trans hp)
  obtain ⟨S,hsub,hfree,he⟩ := attain N
  rw [← he]
  apply (finite_bound hr ha hn hs hsub hfree).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply exp_monotone
  have hg : root N < (p:ℝ)+1 := Nat.lt_floor_add_one _
  change -(p:ℝ)/4 ≤ -(1/16) * root N
  linarith only [param_large hr.large,hg]

def StepHypothesis : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∃ p₀ : ℕ, ∀ p ≥ p₀, Improvement p c

/-- Conditional on the combined one-step assertion, including all analytic inputs. -/
theorem conditional (step : StepHypothesis) : Claim := by
  obtain ⟨_,hc,hc',adv⟩ := step
  exact asymptotic hc hc' adv

end FourTerm
