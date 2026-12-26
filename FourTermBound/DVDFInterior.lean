module

public import FourTermBound.DVDFClassBound

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Paths
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r : ℝ}
  {L : Finset (Pt n)} {f g : Pt n → ℝ} {x y : Pt n}
  {T : Finset (Pt m)} {z w : Pt m} {V W : Slopes n m}
  {R H : Finset (Slopes n m)} {U : Fin n → ℕ}


def inner (r : ℝ) (U : Fin n → ℕ) (i : Fin n) := U i - ⌊r*U i⌋₊

lemma band_lower (hr : 0 ≤ r) (N : ℕ) :
    (1-r)*(band N).card ≤ ((band (N-⌊r*N⌋₊)).card:ℝ) := by
  have he := Nat.floor_le (show 0 ≤ r*N by positivity)
  have ht : (N:ℝ) ≤ ↑(N-⌊r*N⌋₊) + (⌊r*N⌋₊:ℝ) := by
    exact_mod_cast (show N ≤ N-⌊r*N⌋₊+⌊r*N⌋₊ by omega)
  rw [band_size,band_size]
  push_cast
  linarith only [ht,he,hr]

lemma inside : choices m (inner r U) ⊆ choices m U := by
  intro V h
  rw [directions] at h ⊢
  intro i j
  exact in_band.mpr ((in_band.mp (h i j)).trans (Int.ofNat_le.mpr (Nat.sub_le _ _)))

lemma inner_size (hr : 0 ≤ r) (hr' : r ≤ 1) (m : ℕ) (U : Fin n → ℕ) :
    (1-r)^(m*n)*(choices m U).card ≤ ((choices m (inner r U)).card:ℝ) := by
  have hp := sub_nonneg.mpr hr'
  have ht (i : Fin n) :
      (1-r)^m*((band (U i)).card:ℝ)^m ≤ ((band (inner r U i)).card:ℝ)^m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (band_lower hr _) _
  have he := prod_le_prod₀ (s:=univ) (fun i _ =>
    mul_nonneg (pow_nonneg hp m) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (band (U i)).card) m))
    (fun i _ => ht i)
  simpa only [choices,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_pow,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,pow_mul] using he

lemma inner_edge (hr : 0 ≤ r) (hr' : r ≤ 1) (m : ℕ) (U : Fin n → ℕ) :
    edge (choices m U) (choices m (inner r U)) ≤ m*(n:ℝ)*r := by
  have hl := inner_size hr hr' m U
  have ht := one_add_mul_le_pow (show -2 ≤ -r by linarith only [hr']) (m*n)
  rw [← sub_eq_add_neg,Nat.cast_mul] at ht
  have hs : (choices m U).Nonempty := ⟨_,stopped m U⟩
  have hp : 0 < ((choices m U).card:ℝ) := by exact_mod_cast card_pos.mpr hs
  rw [edge,div_le_iff₀ hp,card_sdiff_of_subset inside,Nat.cast_sub (card_le_card inside)]
  linarith only [hl,mul_le_mul_of_nonneg_right ht hp.le]

lemma admissible (hr : r ≤ 1) (h : ∀ i j, |(W i j:ℝ)| ≤ r*U i)
    (hv : V ∈ choices m (inner r U)) : V+W ∈ choices m U ∧ V-W ∈ choices m U := by
  have he (i j) : |V i j| + |W i j| ≤ U i := by
    have ht : (W i j).natAbs ≤ ⌊r*U i⌋₊ := Nat.le_floor (by simpa using h i j)
    have hs := in_band.mp ((directions.mp hv) i j)
    have hu : ⌊r*U i⌋₊ ≤ U i := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hr)
    unfold inner at hs
    rw [Int.natCast_sub hu] at hs
    have hw : |W i j| ≤ (⌊r*U i⌋₊:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast ht
    linarith only [hs,hw]
  constructor
  · exact directions.mpr fun i j => in_band.mpr ((abs_add_le _ _).trans (he i j))
  exact directions.mpr fun i j => in_band.mpr ((abs_sub _ _).trans (he i j))

end DF.Paths
end FourTerm
