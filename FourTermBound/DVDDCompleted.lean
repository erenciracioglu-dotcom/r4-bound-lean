module

public import FourTermBound.DVDDComplete
public import FourTermBound.DVDDDiscard

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

open Matrix
namespace Volume
variable {W : Fin (J.n+d) → Twin J.n d} {v : Twin J.n d} {i j : Fin (J.n+d)}
  {ω : Vec (J.n+d)} {s : ℝ}

variable {S : Finset (Fin (J.n+d))} {K : ℝ}

structure Completed (J : Box) (X : Line J.n d) (W : Fin (J.n+d) → Twin J.n d)
    (ω : Vec (J.n+d)) (S : Finset (Fin (J.n+d))) (K L : ℝ) : Prop where
  family : Family J X W ω
  low : charge J d ω ≤ exp L
  size : ((J.n+d:ℕ):ℝ) ≤ L
  positive : 0 ≤ K
  kept : ∀ i ∉ S, ω i ≤ exp (-K)
  cut : ∀ i ∈ S, ω i = 1 ∧ ∃ k : Fin d, W i = unit J.n k

lemma discard_integer (hw : Whole W) (S : Finset (Fin (J.n+d))) {z : Pt (J.n+d)}
    (he : (q:ℝ) • coordinates W v = asReal z) :
    ∃ p, (q:ℝ) • discard W S v = asReal p := by
  choose T Y hh using hw
  refine ⟨fun j => ∑ i ∈ S, z i*Y i j,?_⟩
  rw [discard_at,smul_sum]
  ext j
  simp only [asReal,Int.cast_sum,Int.cast_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  have hz : (q:ℝ) * coordinates W v i = z i := congrFun he i
  rw [← mul_assoc,hz,hh i]
  rfl

namespace Completed
variable (h : Completed J X W ω S K L)
include h

lemma nn : 0 ≤ L := (Nat.cast_nonneg _).trans h.size

lemma vertical_rows (hi : i ∈ S) : (W i).1 = 0 := by
  obtain ⟨a,ha⟩ := (h.cut i hi).2
  rw [ha]
  rfl

lemma denom : ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp (L+L) ∧
    ∀ x p, ∃ z, (q:ℝ) • discard W S (lattice x p) = asReal z := by
  obtain ⟨a,ha,hb,he⟩ := h.family.whole.denominator h.family.nonzero
    ((bound h.family.tube).trans h.low)
  refine ⟨a,ha,hb,fun x p => ?_⟩
  obtain ⟨z,hz⟩ := he x p
  exact discard_integer h.family.whole S hz

lemma discarded (hz : Tube J X v 1) : Bounded (discard W S v) (exp (L+L)) := by
  intro j
  have hl : (S.card:ℝ) ≤ exp L := by
    have he : S.card ≤ J.n+d := by simpa using card_le_univ S
    exact (Nat.cast_le.mpr he).trans (by linarith only [h.size,add_one_le_exp L])
  rw [discard_at,Finset.sum_apply,exp_add]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (exp_pos L).le)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  have hh := read_bound h.family.tube (h.family.pos i) h.family.whole h.family.nonzero hz
  obtain ⟨he,k,hk⟩ := h.cut i hi
  rw [he,one_mul,mul_one] at hh
  have hu : |(W i).2 j| ≤ 1 := by
    simp only [hk,unit,vertical,axis_real,Pi.single_apply]
    split <;> norm_num
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (hh.trans h.low)

end Completed

end Volume

end DD
end FourTerm
