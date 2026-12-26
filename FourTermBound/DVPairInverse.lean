module

public import FourTermBound.DVSelectPair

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

open Pack
variable {w θ τ H : ℝ} {X Y : ℕ}

def RationalClose (θ H w : ℝ) : Prop :=
  ∃ (q : ℕ) (z : ℤ), 0 < q ∧ (q:ℝ) ≤ exp (3*w) ∧ H^2 * |q*θ-z| ≤ exp (8*w)

lemma many_cost (hw : 100 ≤ w) :
    100 ≤ exp (2*w) * (exp (-w)/2) := by
  rw [← mul_div_assoc,← exp_add,le_div_iff₀ (by norm_num),show 2*w + -w = w/2+w/2 by ring,exp_add]
  nlinarith only [add_one_le_exp (w/2),hw]

lemma many_sites (hX : 0 < X) (hY : 0 < Y) (hw : 100 ≤ w)
    (h : exp (-w) ≤ avg (range X) (fun x => invAmp Y θ τ x)) :
    ∃ S ⊆ range X, 100*(X:ℝ) ≤ exp (2*w)*S.card ∧
      ∀ i ∈ S, |residual ((i:ℝ)*θ+τ)| ≤ exp (2*w)/Y := by
  have h₁ (i : ℕ) (_hi : i ∈ range X) : invAmp Y θ τ i ≤ 1 := by
    rw [invAmp]
    exact inv_le_one_of_one_le₀ (Pack.one _ _)
  have hf := fraction (nonempty_range_iff.mpr hX.ne') h₁ h (exp_pos _).le
  rw [card_range] at hf
  refine ⟨(range X).filter (fun i => exp (-w)/2 ≤ invAmp Y θ τ i),filter_subset _ _,?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_right (many_cost hw) (Nat.cast_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hf (exp_pos _).le
  · intro i hi
    have he := (mem_filter.mp hi).2
    rw [invAmp,Int.cast_natCast,← one_div,le_div_iff₀ (Pack.pos _ _)] at he
    rw [le_div_iff₀ (by exact_mod_cast hY),mul_comm]
    apply (Pack.dist _ _).trans
    apply le_of_mul_le_mul_left _ (by positivity : 0 < exp (-w)/2)
    apply he.trans
    rw [mul_comm]
    exact le_trans (by norm_num : (1:ℝ) ≤ 100) (many_cost hw)

lemma inverse_side (hX : Length b H X) (hY : Length b H Y)
    (hw : 100 ≤ w) (hb : b ≤ w) (hh : exp (7*w) ≤ H)
    (h : exp (-w) ≤ avg (range X) (fun x => invAmp Y θ τ x)) :
    RationalClose θ H w := by
  have hp := (exp_pos _).trans_le hh
  have h₀ : exp (6*w) ≤ H*exp (-b) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [hb]
  have hx := h₀.trans hX.1
  have hy := h₀.trans hY.1
  have hx' : 0 < (X:ℝ) := (exp_pos _).trans_le hx
  have hy' : 0 < (Y:ℝ) := (exp_pos _).trans_le hy
  obtain ⟨S,hS,hs,ht⟩ := many_sites (Nat.cast_pos.mp hx') (Nat.cast_pos.mp hy') hw h
  have hr : 1 ≤ exp (2*w) := one_le_exp (by linarith only [hw])
  have hm := (exp_monotone (show 2*w ≤ 6*w by linarith only [hw])).trans hx
  have he : exp (2*w)^2 * (exp (2*w)/Y) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hy',one_mul,sq,← exp_add,← exp_add]
    exact (exp_monotone (by linarith only)).trans hy
  obtain ⟨q,z,hq,hq',hz⟩ := Rotation.many hS hr hm hs (by positivity) he ht
  refine ⟨q,z,hq,hq'.trans ?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp w by
      linarith only [hw,add_one_le_exp w]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only
  · have ha : (Y:ℝ)*(X:ℝ) * |q*θ-z| ≤ exp (6*w) := by
      rw [mul_assoc]
      apply (mul_le_mul_of_nonneg_left hz hy'.le).trans
      rw [← mul_div_assoc,mul_div_cancel₀ _ hy'.ne',sq,← exp_add,← exp_add,exp_le_exp]
      linarith only
    have hxy := mul_le_mul hY.1 hX.1 (by positivity) hy'.le
    have hd := (mul_le_mul_of_nonneg_right hxy (abs_nonneg _)).trans ha
    apply le_of_mul_le_mul_left _ (mul_pos (exp_pos (-b)) (exp_pos (-b)))
    apply le_trans _ (hd.trans (show exp (6*w) ≤ exp (-b)*exp (-b)*exp (8*w) by
      rw [← exp_add,← exp_add,exp_le_exp]
      linarith only [hb]))
    exact le_of_eq (by ring)

end DJ
end FourTerm
