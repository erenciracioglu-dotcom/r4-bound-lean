module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import FourTermBound.DVRotationCount

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Rotation
variable {M : ℕ} {S : Finset ℕ} {θ τ R δ : ℝ}

lemma lift_algebra {L m a q : ℝ} (hm : R ≤ m) (hR : 1 ≤ R) (hδ : 0 ≤ δ)
    (hp : 0 ≤ L) (hq : 0 ≤ q) (hq' : q ≤ 2*R) (ht : R*L ≤ 1) (hs : R^2*δ ≤ 1)
    (ha : 100*m ≤ R*a) (hc : a*L ≤ (m*L+2*q*δ+1)*(2*q*δ+L)) :
    m*L ≤ R^2*δ := by
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hu : R*(2*q*δ) ≤ 4*R^2*δ := by
    linarith only [mul_le_mul_of_nonneg_right hq' (mul_nonneg hr hδ)]
  have hh : 2*q*δ ≤ 4 := by
    linarith only [le_mul_of_one_le_left (by positivity : 0 ≤ 2*q*δ) hR,hu,hs]
  have he : (m*L+2*q*δ+1) * (R*(2*q*δ+L)) ≤ (m*L+5) * (R*(2*q*δ+L)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hh]) (by positivity)
  have h : 0 ≤ m*L := mul_nonneg (hr.trans hm) hp
  have hi : R*(2*q*δ+L) ≤ 5 := by linarith only [ht,hu,hs]
  linarith only [he,hu,ht,h,mul_le_mul_of_nonneg_left hc hr,mul_le_mul_of_nonneg_right ha hp,
    mul_le_mul_of_nonneg_right hm hp,mul_le_mul_of_nonneg_left hi h,mul_nonneg (sq_nonneg R) hδ]

theorem many (hM : S ⊆ range M) (hR : 1 ≤ R) (hm : R ≤ M)
    (ha : 100*(M:ℝ) ≤ R*S.card) (hδ : 0 ≤ δ) (hs : R^2*δ ≤ 1)
    (h : ∀ i ∈ S, |residual ((i:ℝ)*θ+τ)| ≤ δ) :
    ∃ (q : ℕ) (b : ℤ), 0 < q ∧ (q:ℝ) ≤ 2*R ∧ M * |q*θ-b| ≤ R^2*δ := by
  have h₀ : 0 < R := zero_lt_one.trans_le hR
  have hp : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,mul_zero] at ha
    linarith only [ha,hR,hm]
  obtain ⟨q,hq,hq',ht⟩ := Real.exists_nat_abs_mul_sub_round_le θ (Nat.ceil_pos.mpr h₀)
  let b := round (q*θ)
  let t := (q:ℝ)*θ-b
  have hq₂ : (q:ℝ) ≤ 2*R := by
    linarith only [hR,Nat.ceil_lt_add_one h₀.le,(Nat.cast_le.mpr hq' : (q:ℝ) ≤ ⌈R⌉₊)]
  have ht' : R*|t| ≤ 1 := by
    have hw : (⌈R⌉₊:ℝ)+1 > 0 := by positivity
    have he := (le_div_iff₀ hw).mp ht
    unfold t b
    linarith only [he,mul_le_mul_of_nonneg_right (Nat.le_ceil R)
      (abs_nonneg ((q:ℝ)*θ-round (q*θ))),abs_nonneg ((q:ℝ)*θ-round (q*θ))]
  refine ⟨q,b,hq,hq₂,?_⟩
  let m (i : ℕ) := (q:ℤ)*nearest ((i:ℝ)*θ+τ) - i*b
  apply lift_algebra hm hR hδ (abs_nonneg t) (Nat.cast_nonneg q) hq₂ ht' hs ha
  apply count_lifts hp hM m
  intro i hi j hj
  have e : ((i:ℝ)-j)*t - (m i - m j:ℝ) =
      q*(residual ((i:ℝ)*θ+τ) - residual ((j:ℝ)*θ+τ)) := by
    simp only [t,m,residual,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    ring
  rw [e,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (h i hi) (h j hj))) (Nat.cast_nonneg q))
  exact le_of_eq (by ring)

end Rotation
end FourTerm
