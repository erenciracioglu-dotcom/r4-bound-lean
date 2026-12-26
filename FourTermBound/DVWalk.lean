module

public import FourTermBound.DVAngleSum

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
variable {f : Pt n → ℂ} {L : Pt n → ℝ} {s : Pt n} {ε θ : ℝ}

lemma walk (h : ∀ y, ‖f (y+s)-f y*wave (L y)‖ ≤ ε) (x : Pt n) (m : ℕ) :
    ‖f (x+m • s) - f x * wave (∑ i ∈ range m, L (x+i • s))‖ ≤ m*ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,wave.add,succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm _ ε]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f (x+m • s) * wave (L (x+m • s))) _).trans
    apply add_le_add (h _)
    rw [← mul_assoc,← sub_mul,norm_mul,wave.norm,mul_one]
    exact ih

lemma affine_total (h : Affine L) (x s : Pt n) (m : ℕ) :
    2 * (∑ i ∈ range m, L (x+i • s)) =
      (m:ℝ)*(2*L x + (m-1)*(L (x+s)-L x)) := by
  have he (i : ℕ) : L (x+i • s) = L x + i*(L (x+s)-L x) := by
    obtain ⟨A,hA⟩ := h.linear_exists
    rw [hA (x+i • s),hA (x+s),hA x,map_add,map_add,map_nsmul,nsmul_eq_mul]
    ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih,he,Nat.cast_succ]
    ring

lemma endpoints (h : Affine L) (x s : Pt n) (m : ℕ) (hm : 0 < m) :
    (∑ i ∈ range (2*m), L (x+i • s)) =
      m*(L x + L (x+(2*m-1) • s)) := by
  have he (i : ℕ) : L (x+i • s) = L x + i*(L (x+s)-L x) := by
    obtain ⟨A,hA⟩ := h.linear_exists
    rw [hA (x+i • s),hA (x+s),hA x,map_add,map_add,map_nsmul,nsmul_eq_mul]
    ring
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [affine_total h,he (2*m-1),Nat.cast_sub (by omega : 1 ≤ 2*m)]
  push_cast
  ring

lemma residual_add (x y : ℝ) : |residual (x+y)| ≤ |residual x| + |residual y| := by
  apply (residual_le _ (nearest x+nearest y)).trans
  rw [Int.cast_add,show x+y-((nearest x:ℝ)+nearest y) = residual x + residual y by
    unfold residual; ring]
  exact abs_add_le _ _

lemma residual_sign (q : ℤ) (x : ℝ) :
    |residual (q.natAbs*x)| ≤ |residual (q*x)| := by
  rw [show (q.natAbs:ℝ) = |(q:ℝ)| by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]]
  rcases abs_choice (q:ℝ) with he|he
  · exact le_of_eq (by rw [he])
  · apply (residual_le _ (-nearest (q*x))).trans
    rw [he,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm]
    exact le_rfl

lemma walk_phase {q : ℤ} (hq : q ≠ 0) (h : Affine L) (x s : Pt n)
    (h₁ : |residual (q*(L x-θ))| ≤ ε)
    (h₂ : |residual (q*(L (x+(2*q.natAbs-1) • s)-θ))| ≤ ε) :
    |residual ((∑ i ∈ range (2*q.natAbs), L (x+i • s)) - ((2*q.natAbs:ℕ):ℝ)*θ)| ≤ 2*ε := by
  rw [endpoints h x s _ (Int.natAbs_pos.mpr hq),Nat.cast_mul,Nat.cast_ofNat,
    show (q.natAbs:ℝ)*(L x + L (x+(2*q.natAbs-1) • s)) - 2*q.natAbs*θ =
      q.natAbs*(L x-θ) + q.natAbs*(L (x+(2*q.natAbs-1) • s)-θ) by ring]
  apply (residual_add _ _).trans
  rw [two_mul ε]
  exact add_le_add ((residual_sign q _).trans h₁) ((residual_sign q _).trans h₂)

lemma wave_residual (x y : ℝ) : ‖wave x - wave y‖ ≤ 8*|residual (x-y)| := by
  have he : wave x-wave y = (wave (residual (x-y))-1)*wave y := by
    rw [wave.reduced,sub_mul,← wave.add,sub_add_cancel,one_mul]
  rw [he,norm_mul,wave.norm,mul_one]
  exact wave.upper _

end DJ
end FourTerm
