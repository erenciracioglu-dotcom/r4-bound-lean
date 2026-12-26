module

public import FourTermBound.DVPairInverse
public import FourTermBound.DVMesh

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

variable {r w : ℝ} {u : Pt k} {μ ν : Vec a}

def budgetPair (a : ℕ) (r : ℝ) := r/(1000*a)

lemma Input.band (h : Input C b R U F N) (hc : 100 ≤ b) (hr : b^10 ≤ r) (ha : 0 < a) :
    b ≤ budgetPair a r := by
  have he := mul_le_mul_of_nonneg_left h.axes (by positivity : 0 ≤ 1000*b)
  rw [budgetPair,le_div_iff₀ (by positivity)]
  apply le_trans _ hr
  linarith only [he,power_step hc (by decide : 2 < 3),power_step hc (by decide : 3 < 10),
    sq_nonneg b]

lemma Input.margin (h : Input C b R U F N) (hc : 100000 ≤ C) (hr : b^10 ≤ r) (ha : 0 < a) :
    pairBudget d r + 21*r < l*budgetPair a r := by
  have hp : 0 < r := by linarith only [(h.r_size hr).1]
  have ht : 100000*(a:ℝ)*(1+d) ≤ l := by
    exact_mod_cast (Nat.mul_le_mul_right (1+d) (Nat.mul_le_mul_right a hc)).trans h.pairs
  rw [budgetPair,← mul_div_assoc,lt_div_iff₀ (by positivity),pairBudget]
  linarith only [mul_le_mul_of_nonneg_right ht hp.le,
    show 0 < r*a by positivity,show 0 ≤ r*a*(d:ℝ) by positivity]

lemma Input.big (h : Input C b R U F N) (hc : 100000 ≤ C) : 100 ≤ b :=
  le_trans (by exact_mod_cast (show 100 ≤ C by omega)) h.threshold

theorem pair_inverse (h : Input C b R U F N) (hr : b^10 ≤ r)
    (hc : 100000 ≤ C) (ha : 0 < a) (hν : Observed R U F g b r u ν)
    (hμ : Observed R U F g b r u μ) (i : Fin a)
    (hi : exp (7*budgetPair a r) ≤ N i) :
    RationalClose ((U.step:ℝ)^2 * (ν i-μ i)) (N i) (budgetPair a r) := by
  obtain ⟨W,hW,hc',t,ht⟩ := two_observed h hr hν hμ i
  obtain ⟨j,hj⟩ := pick_pair (R:=R) (U:=U) (i:=i) hW hc' ht (h.margin hc hr ha)
  have hb := h.big hc
  have hw := h.band hb hr ha
  exact inverse_side (h.paired i j).1 (h.paired i j).2 (hb.trans hw) hw hi hj

lemma Input.band_total (h : Input C b R U F N) (hr : b^10 ≤ r) (ha : 0 < a) :
    a * (50*budgetPair a r) ≤ r/2 := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have he : 0 < r := by linarith only [(h.r_size hr).1]
  unfold budgetPair
  field_simp
  linarith only [he]

end DJ
end FourTerm
