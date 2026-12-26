module

public import FourTermBound.DVPackedGaps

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


def Near (s : Finset ℤ) (θ c δ : ℝ) :=
  ∀ x ∈ s, ∃ z : ℤ, |x*θ+c-z| ≤ δ

lemma Near.gap (hn : Near s θ c δ) (hs : s ⊆ band U) (hd : K*d < 2*U+1)
    (hk : 2*(2*U+1) ≤ K*s.card) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ z : ℤ, |(q:ℝ)*d*θ-z| ≤ 2*δ := by
  obtain ⟨q,hq,hk,x,hx,y,hy,e⟩ := packed hs hd hk
  obtain ⟨u,hu⟩ := hn x hx
  obtain ⟨v,hv⟩ := hn y hy
  have ht : (x:ℝ)-y = (q:ℝ)*d := by exact_mod_cast e
  refine ⟨q,hq,hk,u-v,?_⟩
  rw [Int.cast_sub,← ht,show ((x:ℝ)-y)*θ-(u-v) = (x*θ+c-u)-(y*θ+c-v) by ring]
  exact (abs_sub _ _).trans ((add_le_add hu hv).trans_eq (two_mul _).symm)

lemma forbidden (hk : 0 < K) (hδ : 0 < δ) (hK : 8*K*δ < 1)
    (hr : 3*δ ≤ |r|) (hr' : |r| ≤ 5*K*δ) (z : ℤ) :
    2*δ < |r-z| := by
  by_contra! hf
  have hh := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ K by exact_mod_cast hk) hδ.le
  have hz : |(z:ℝ)| < 1 := by
    have ht : |(z:ℝ)| ≤ |r| + |r-z| := by
      simpa only [sub_sub_cancel] using abs_sub r (r-z)
    linarith only [hf,hh,hK,hr',ht,hδ]
  have h : |z| < 1 := by exact_mod_cast hz
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  rw [show z = 0 by omega,Int.cast_zero,sub_zero] at hf
  linarith only [hf,hr,hδ]

lemma scale_gap (hr : 0 < r) (hr' : r ≤ 2*δ) :
    ∃ h : ℕ, 0 < h ∧ 3*δ ≤ h*r ∧ h*r ≤ 5*δ := by
  have hp : 0 < δ := by linarith only [hr,hr']
  let h := ⌈3*δ/r⌉₊
  refine ⟨h,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · exact (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have ht := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (show 0 ≤ 3*δ/r by positivity)).le hr.le
  rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul] at ht
  exact ht.trans (by linarith only [hr'])

end DD
end FourTerm
