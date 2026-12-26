module

public import FourTermBound.DVXAtoms

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DX
variable {d : ℕ}

/-- The geometric sum of a wave over an interval of integers. -/
lemma geo_sum (θ : ℝ) (a : ℤ) (n : ℕ) :
    (∑ t ∈ Icc a (a+n), wave (θ * (t:ℝ))) * (wave θ - 1) =
      wave (θ * ((a:ℝ)+n+1)) - wave (θ * (a:ℝ)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,add_zero,Icc_self,sum_singleton]
    have e : θ * ((a:ℝ)+1) = θ * (a:ℝ) + θ := by ring
    rw [e,wave.add]
    ring
  | succ n ih =>
    have hI : Icc a (a+(n+1:ℕ)) = insert (a+(n+1:ℕ)) (Icc a (a+n)) := by
      ext t
      simp only [mem_Icc,mem_insert]
      omega
    have hn : a+(n+1:ℕ) ∉ Icc a (a+n) := by
      simp only [mem_Icc,not_and,not_le]
      intro _
      omega
    have e1 : θ * (((a+(n+1:ℕ) : ℤ)):ℝ) = θ * ((a:ℝ)+n+1) := by
      push_cast
      ring
    have e2 : θ * ((a:ℝ)+((n+1:ℕ):ℝ)+1) = θ * ((a:ℝ)+n+1) + θ := by
      push_cast
      ring
    rw [hI,sum_insert hn,add_mul,ih,e1,e2,wave.add]
    ring

/-- A geometric sum of waves times the distance of its ratio from one is at
most two, whatever the interval. -/
lemma geo_bound (θ : ℝ) (a b : ℤ) :
    ‖∑ t ∈ Icc a b, wave (θ * (t:ℝ))‖ * ‖wave θ - 1‖ ≤ 2 := by
  by_cases h : a ≤ b
  · obtain ⟨n,rfl⟩ := Int.le.dest h
    rw [← norm_mul,geo_sum θ a n]
    apply (norm_sub_le _ _).trans
    rw [wave_norm,wave_norm]
    norm_num
  · rw [Icc_eq_empty h,sum_empty,norm_zero,zero_mul]
    norm_num
lemma geo_card (θ : ℝ) (I : Finset ℤ) : ‖∑ t ∈ I, wave (θ * (t:ℝ))‖ ≤ I.card := by
  apply (norm_sum_le _ _).trans
  simp only [wave_norm,sum_const,nsmul_eq_mul,mul_one]
  exact le_rfl

/-- The sum of a wave with an affine phase over a product of sets of
integers is a product of sums in one variable. -/
lemma brick_sum (I : Fin d → Finset ℤ) (κ : ℝ) (θ : Fin d → ℝ) :
    ∑ v ∈ Fintype.piFinset I, wave (κ + ∑ i, θ i * (v i:ℝ)) =
      wave κ * ∏ i, ∑ t ∈ I i, wave (θ i * (t:ℝ)) := by
  rw [prod_univ_sum,mul_sum]
  exact sum_congr rfl fun v _ => by rw [wave.add,wave.sum]

end DX
end FourTerm
