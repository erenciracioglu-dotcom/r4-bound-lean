module

public import FourTermBound.DVDCFamily
public import FourTermBound.DVDCInteger

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

variable {x y z : Residue J} {a b : ℕ} {μ : Residue J → ℝ}

variable {H L : ℝ}

lemma normalized (ha : 0 < avg J.sites f) : av (scaled J f) = 1 := by
  rw [show scaled J f = (fun x => f (read J x)*(avg J.sites f)⁻¹)
    from funext fun _ => div_eq_mul_inv _ _,av_right,come_back,mul_inv_cancel₀ ha.ne']

lemma normalization (hf : ∀ x ∈ J.sites, 0 ≤ f x ∧ f x ≤ 1)
    (ha : exp (-L) ≤ avg J.sites f) : Capped (scaled J f) (exp L) := by
  have hp := (exp_pos _).trans_le ha
  constructor
  · exact fun x => div_nonneg (hf _ (read_mem x)).1 hp.le
  intro x
  rw [scaled,div_le_iff₀ hp]
  apply (hf _ (read_mem x)).2.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (exp_pos _).le)
  rw [← exp_add,add_neg_cancel,exp_zero]

theorem failure (hj : Sides J N) (hs : ∀ i, 100 ≤ J.H i)
    (hf : Sparse J f) (ha : exp (-L) ≤ avg J.sites f) (hl : 2 ≤ L)
    (hh : 10^150 ≤ H) :
    ∃ g, Family (scaled J f) g ∧ ¬ Stable H L g := by
  have hu : 2 ≤ H := le_trans (by norm_num) hh
  by_contra! hn
  exact obstruction hj hs hf (order_pos hu hl) (order_even H L) (allowance_large hu)
    (priced hh) (all_tests hu hl (normalization hf.bounds ha)
      (normalized ((exp_pos _).trans_le ha)) hn)

def length (t : ℝ) := 2*complexity t

lemma length_large (t : ℝ) : 2 ≤ DC.length t := by
  rw [DC.length]
  linarith only [complexity_lower t]

lemma length_mean (ht : 0 < t) {α : ℝ} (ha : t/4 ≤ α) :
    exp (-DC.length t) ≤ α := by
  have he : log (4/t) ≤ DC.length t := by
    rw [show (4:ℝ)/t = 2*(2/t) by ring,log_mul (by norm_num) (by positivity),DC.length]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      complexity_lower t,show log (2/t) ≤ complexity t from le_max_right _ _]
  apply le_trans _ ha
  rw [exp_neg,← inv_div (4:ℝ) t,inv_le_inv₀ (exp_pos _) (by positivity)]
  exact (log_le_iff_le_exp (by positivity)).mp he

end DC
end FourTerm
