module

public import FourTermBound.DVPairBudget
public import FourTermBound.DVInputBounds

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

variable (call : Call p C δ w t I f U)
  {r : ℝ}
open Cubes.Count

include call

lemma very_large : 1000000 ≤ P p := by
  have h : 100 ≤ B p := call.forecast.large
  have hh := pow_le_pow_left₀ (by norm_num) h 3
  norm_num at hh
  exact hh.trans (call.power_P (by decide))

lemma num_words (hn : (n:ℝ) ≤ B p) :
    (Fintype.card (Mono n):ℝ) ≤ P p := by
  have h : 100 ≤ B p := call.forecast.large
  apply (Nat.cast_le (α:=ℝ) |>.mpr mon_count).trans
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have hc : (n:ℝ)+1 ≤ 2*B p := by linarith only [hn,h]
  apply (pow_le_pow_left₀ (by positivity) hc 2).trans
  linarith only [power_step h (by decide : 2 < 3),call.power_P (by decide : 3 ≤ 10^25),
    sq_nonneg (B p)]

lemma pair_product {ι : Type} [Fintype ι] {x y : ι → ℝ} {k : ℕ}
    (hd : (Fintype.card ι:ℝ) ≤ 2 * P p)
    (hr : 0 ≤ r) (h : ∀ i, PairBound (P p^k) r (x i) (y i)) :
    PairBound (P p^(k+2)) r (∏ i, x i) (∏ i, y i) := by
  apply (PairBound.product hr h univ).increase hr
  rw [card_univ]
  have hp : 100 ≤ P p := by linarith only [call.high_P]
  have hk : 1 ≤ P p^k := one_le_pow₀ (by linarith only [hp])
  apply (mul_le_mul hd (by linarith only [hk] : P p^k+1 ≤ 2*P p^k)
    (by positivity) (by positivity)).trans
  have he := power_step hp (by decide : 1 < 2)
  rw [pow_one] at he
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ P p^k),
    mul_pos (by positivity : 0 < P p^k) (by linarith only [hp] : 0 < P p)]

lemma scalar_budget :
    2001*P p + (2*B p^6+3) + (2001*P p + 10*P p) ≤ P p^2 := by
  have hh := very_large call
  linarith only [call.power_P (by decide : 6 ≤ 10^25),hh,
    mul_le_mul_of_nonneg_right hh (by linarith only [hh] : 0 ≤ P p)]

end DN
end FourTerm
