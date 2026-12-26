module

public import FourTermBound.DVLinearPhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Branch
variable (hb : 100000000 ≤ b)

def scale (b : ℝ) := 2*b^6+200000*(2*b)^3*(10*b^6)
def depth (b : ℝ) := ⌈b^27⌉₊

include hb

lemma one : 1 ≤ b := by linarith only [hb]
lemma large : 100 ≤ b := by linarith only [hb]
lemma basic {i : ℕ} (hi : 0 < i) : b ≤ b^i :=
  le_self_pow₀ (one hb) hi.ne'
lemma room {i j : ℕ} (hij : i < j) : 100000000*b^i ≤ b^j := by
  have ht := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ b^i)
  rw [← pow_succ'] at ht
  exact ht.trans (pow_le_pow_right₀ (one hb) hij)

lemma scale_low : 10*b^6 ≤ scale b := by
  unfold scale
  linarith only [room hb (by decide : 6 < 9),basic hb (by decide : 0 < 6),hb]

lemma scale_high : scale b ≤ b^10 := by
  unfold scale
  linarith only [room hb (by decide : 9 < 10),room hb (by decide : 6 < 9),
    basic hb (by decide : 0 < 6),hb]

lemma scale_base : 100 ≤ scale b := by
  linarith only [scale_low hb,basic hb (by decide : 0 < 6),hb]

lemma width (hn : (n:ℝ) ≤ b) (hd : (d:ℝ) ≤ b) (hk : (k:ℝ) ≤ b)
    (hm : m ≤ k*(n+n+d+1)+d) : (m:ℝ) ≤ b^3 := by
  have hh : (m:ℝ) ≤ k*((n:ℝ)+n+d+1)+d := by exact_mod_cast hm
  have he := mul_le_mul hk (show (n:ℝ)+n+d+1 ≤ 4*b by linarith only [hb,hn,hd])
    (by positivity) (by positivity)
  linarith only [hh,he,hd,room hb (by decide : 2 < 3),basic hb (by decide : 0 < 2),hb]

lemma price (hm : (m:ℝ) ≤ b^3) :
    10000*scale b*(1+m) ≤ b^21 := by
  have hu := mul_le_mul (scale_high hb)
    (show 1+(m:ℝ) ≤ 2*b^3 by linarith only [hm,basic hb (by decide : 0 < 3),hb])
    (by positivity) (by positivity)
  linarith only [hu,room hb (by decide : 13 < 21),basic hb (by decide : 0 < 13),hb]

lemma count (hm : (m:ℝ) ≤ b^3) (ht : (t:ℝ) ≤ 6*m*b^21) : (t:ℝ)+1 ≤ b^25 := by
  linarith only [ht,mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ b^21),
    room hb (by decide : 24 < 25),basic hb (by decide : 0 < 24),hb]

lemma allowance (hk : (k:ℝ) ≤ b) : ((k:ℝ)+1)*b^25 < depth b := by
  apply lt_of_lt_of_le _ (Nat.le_ceil _)
  linarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ b^25),
    room hb (by decide : 26 < 27),room hb (by decide : 25 < 26),
    basic hb (by decide : 0 < 25),hb]

lemma accumulated : ((depth b:ℝ)+1)*b^6 ≤ b^34 := by
  have ht : (depth b:ℝ) < b^27+1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [mul_le_mul_of_nonneg_right ht.le (by positivity : 0 ≤ b^6),
    room hb (by decide : 33 < 34),room hb (by decide : 6 < 33),
    basic hb (by decide : 0 < 6),hb]

end Branch

end DE
end FourTerm
