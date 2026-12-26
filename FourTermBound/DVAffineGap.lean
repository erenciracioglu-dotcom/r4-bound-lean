module

public import FourTermBound.DVTranslatedGap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DD
variable {s : Finset ℤ} {K U d q j h : ℕ} {θ c δ r : ℝ} {z : ℤ}


lemma short_stride (hq : q ≤ K) (hh : (h:ℝ)*r ≤ 5*δ)
    (hr : 0 < r) (hU : 5*(K:ℝ)^2*δ < (2*U+1)*r) : K*(q*h) < 2*U+1 := by
  have hq' : (q:ℝ) ≤ K := by exact_mod_cast hq
  have he : (K:ℝ)*(q*h) < (2*(U:ℝ)+1) := by
    apply lt_of_mul_lt_mul_right _ hr.le
    calc
      _ = (K:ℝ)*q*(h*r) := by ring
      _ ≤ (K:ℝ)*K*(5*δ) := mul_le_mul (mul_le_mul_of_nonneg_left hq' (by positivity))
        hh (by positivity) (by positivity)
      _ = 5*(K:ℝ)^2*δ := by ring
      _ < _ := hU
  exact_mod_cast he

lemma second_gap (hδ : 0 < δ) (hK : 8*K*δ < 1)
    (hj : 0 < j) (hj' : j ≤ K) (hr : 3*δ ≤ h*|r|) (hr' : h*|r| ≤ 5*δ) (w : ℤ) :
    2*δ < |j*h*r-w| := by
  have he : |j*h*r| = (j:ℝ)*(h*|r|) := by rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast,mul_assoc]
  apply forbidden (hj.trans_le hj') hδ hK _ _ w
  · rw [he]
    exact hr.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hj))
  rw [he,mul_comm (5:ℝ),mul_assoc]
  exact mul_le_mul (by exact_mod_cast hj') hr' (by positivity) (by positivity)

/-- DD §1 with an arbitrary real offset. The two packing steps
use the same finite interval and do not discard any short residues. -/
theorem gap (hn : Near s θ c δ) (hs : s ⊆ band U) (hd : K < 2*U+1)
    (hk : 2*(2*U+1) ≤ K*s.card) (hδ : 0 < δ) (hK : 8*K*δ < 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ z : ℤ,
      (2*U+1)*|(q:ℝ)*θ-z| ≤ 5*(K:ℝ)^2*δ := by
  obtain ⟨q,hq,hq',z,he⟩ := hn.gap hs (d:=1) (by simpa using hd) hk
  rw [Nat.cast_one,mul_one] at he
  refine ⟨q,hq,hq',z,?_⟩
  by_contra! hl
  let r := (q:ℝ)*θ-z
  have hp : 0 < |r| := by
    by_contra! hx
    have hh : (2*(U:ℝ)+1)*|r| ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
    exact not_lt_of_ge (hh.trans (by positivity)) hl
  obtain ⟨h,_,ha,hb⟩ := scale_gap hp he
  obtain ⟨j,hj,hj',w,hw⟩ := hn.gap hs (short_stride hq' hb hp hl) hk
  have hf := second_gap hδ hK hj hj' ha hb (w - (j:ℤ)*h*z)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at hf
  rw [Nat.cast_mul] at hw
  rw [show (j:ℝ)*h*r-(w-j*h*z) = j*(q*h)*θ-w by unfold r; ring] at hf
  exact hf.not_ge hw

end DD
end FourTerm
