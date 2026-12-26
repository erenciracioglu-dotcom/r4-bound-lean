module

public import FourTermBound.DVFinalBudget
public import FourTermBound.DVDIFamily

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

namespace Menu
variable {x r H y : ℝ} {M : ℕ}

def cost (p : ℕ) (w : ℝ) := returnScale (budget p w) ^ 8100000
def pieces (H : ℝ) : ℕ := ⌈exp (100*H)⌉₊

structure Budget (x H b : ℝ) : Prop where
  big : 100 ≤ x
  high : x^5 ≤ H
  room : 1000 * H * x ≤ b

lemma sufficient (hx : 100 ≤ x) (hr : x ≤ r) :
    Budget x (r^8100000) (r^9000000) := by
  have hr' : 100 ≤ r := hx.trans hr
  have hp : 1 ≤ r := by linarith only [hr']
  refine ⟨hx,(pow_le_pow_left₀ (by linarith only [hx]) hr _).trans
    (pow_le_pow_right₀ hp (by decide)),?_⟩
  calc
    _ ≤ 1000 * r^8100000 * r := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 1000 * r^8100001 := by rw [mul_assoc,← pow_succ]
    _ ≤ r^2 * r^8100001 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hr']) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hp (by decide)

lemma final_cost (hx : 100 ≤ B p) (w : ℝ) : Budget (B p) (cost p w) (finalBudget p w) :=
  sufficient hx ((budget_ge _ _).trans (le_self_pow₀
    (show 1 ≤ budget p w by linarith only [hx,budget_ge p w]) (by decide)))

namespace Budget
variable (h : Budget x H b)
include h
lemma dominates : x ≤ H :=
  (le_self_pow₀ (by linarith only [h.big]) (by decide : (5:ℕ) ≠ 0)).trans h.high

lemma large : 100 ≤ H := h.big.trans h.dominates

lemma free : 1000*H ≤ b :=
  (le_mul_of_one_le_right (by linarith only [h.large] : 0 ≤ 1000*H)
    (show 1 ≤ x by linarith only [h.big])).trans h.room

lemma many : 100 ≤ pieces H := by
  have hl : (100:ℝ) ≤ pieces H :=
    le_trans (by linarith only [h.large,add_one_le_exp (100*H)] : 100 ≤ exp (100*H))
      (Nat.le_ceil _)
  exact_mod_cast hl

lemma partition : exp x * (pieces H:ℝ)^4 ≤ exp b := by
  have hp : 0 < (pieces H:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : (0:ℕ) < 100) h.many)
  have hl : log (pieces H:ℝ) ≤ 100*H+1 :=
    (ceil_log (show 1 ≤ 100*H by linarith only [h.large])).2
  rw [← exp_log hp,← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_ofNat]
  linarith only [h.dominates,h.large,h.free,hl]

lemma loss {n : ℕ} (hn : (n:ℝ) ≤ x) :
    2*(n:ℝ)/pieces H ≤ DI.threshold x/8 := by
  have hp : 0 < (pieces H:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : (0:ℕ) < 100) h.many)
  rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 8),DI.threshold]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (exp_pos _).le)
  rw [← exp_add]
  linarith only [hn,h.high,h.dominates,h.large,add_one_le_exp (-(x^5)+100*H)]
end Budget

end Menu
end DN
end FourTerm
