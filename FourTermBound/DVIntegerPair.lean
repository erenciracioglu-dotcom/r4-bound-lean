module

public import FourTermBound.DVApproxCount
public import FourTermBound.DVBandwidth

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

variable {w H : ℝ} {m step : ℕ} {v i : ℤ}

lemma range_distance (hi : i ∈ rangeInt m) (hv : v ∈ rangeInt m) :
    |(i:ℝ)-v| ≤ m := by
  rw [rangeInt,mem_Ico] at hi hv
  exact_mod_cast (show |i-v| ≤ (m:ℤ) by rw [abs_le]; omega)

lemma numerator_bound {q z : ℤ} (hm : 0 < m) (hw : 100 ≤ w) (hi : i ∈ rangeInt m)
    (hv : v ∈ rangeInt m) (hq : |(q:ℝ)| ≤ exp (15*w))
    (hz : |(q:ℝ)*((i:ℝ)-v) - m*z| ≤ exp (15*w)) : |(z:ℝ)| ≤ exp (16*w) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  rw [← abs_of_pos (by positivity : 0 < (m:ℝ)),← abs_mul,abs_of_pos (by positivity : 0 < (m:ℝ))]
  have he : |(q:ℝ)*((i:ℝ)-v)| ≤ exp (15*w)*m := by
    rw [abs_mul]
    exact mul_le_mul hq (range_distance hi hv) (abs_nonneg _) (exp_pos _).le
  have hx := abs_sub ((q:ℝ)*((i:ℝ)-v)) ((q:ℝ)*((i:ℝ)-v) - m*z)
  rw [sub_sub_cancel] at hx
  have hf : 2*exp (15*w) ≤ exp (16*w) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp w by linarith only [hw,add_one_le_exp w]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only
  linarith only [hx,he,hz,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) m),
    le_mul_of_one_le_right (exp_pos (15*w)).le hm']

theorem close_within (hw : 100 ≤ w) (hb : b ≤ w) (hm : 0 < m)
    (hl : (m:ℝ) ≤ exp (7*b)*H^2) (hs : 0 < step) (hs' : (step:ℝ) ≤ exp b)
    (hi : i ∈ rangeInt m) (hv : v ∈ rangeInt m)
    (h : RationalClose ((step:ℝ)^2 * ((i:ℝ)/m-v/m)) H w) :
    ∃ q z, Within m v i w q z := by
  obtain ⟨p,z,hp,hp',hz⟩ := h
  let q := ((p*step^2:ℕ):ℤ)
  have hq : 1 ≤ (q:ℝ) := by
    have he : 1 ≤ p*step^2 := Nat.mul_pos hp (pow_pos hs _)
    unfold q
    exact_mod_cast he
  have hq' : |(q:ℝ)| ≤ exp (15*w) := by
    rw [abs_of_pos (zero_lt_one.trans_le hq)]
    unfold q
    push_cast
    apply le_trans (mul_le_mul hp' (pow_le_pow_left₀ (Nat.cast_nonneg _) hs' 2)
      (by positivity) (exp_pos _).le)
    rw [sq,← exp_add,← exp_add,exp_le_exp]
    linarith only [hb,hw]
  have he : |(q:ℝ)*((i:ℝ)-v) - m*z| ≤ exp (15*w) := by
    rw [show (q:ℝ)*((i:ℝ)-v) - m*z =
        m*(p*((step:ℝ)^2*((i:ℝ)/m-v/m))-z) by
      unfold q; push_cast; field_simp,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply le_trans (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hb]
  exact ⟨q,z,hq,hq'.trans (exp_monotone (by linarith only [hw])),
    numerator_bound hm hw hi hv hq' he,he⟩

theorem axis_count {S : Finset ℤ} (hw : 100 ≤ w) (hb : b ≤ w) (hm : 0 < m)
    (hl : (m:ℝ) ≤ exp (7*b)*H^2) (hs : 0 < step) (hs' : (step:ℝ) ≤ exp b)
    (hH : 0 ≤ H) (hS : S ⊆ rangeInt m) (hv : v ∈ rangeInt m)
    (h : ∀ i ∈ S, exp (7*w) ≤ H → RationalClose
      ((step:ℝ)^2 * ((i:ℝ)/m-v/m)) H w) :
    (S.card:ℝ) ≤ exp (50*w) := by
  by_cases hh : exp (7*w) ≤ H
  · exact within_count hw fun i hi => close_within hw hb hm hl hs hs' (hS hi) hv (h i hi hh)
  · apply le_trans (Nat.cast_le.mpr (card_le_card hS))
    rw [rangeInt,Int.card_Ico,sub_zero,Int.toNat_natCast]
    apply hl.trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH (le_of_not_ge hh) 2) (exp_pos _).le).trans
    rw [sq,← exp_add,← exp_add,exp_le_exp]
    linarith only [hw,hb]

end DJ
end FourTerm
