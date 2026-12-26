module

public import FourTermBound.DVDFClassBound
public import FourTermBound.DVDGWindow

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

open DG
variable {S : Progressions J.n} {A : Axes J.n} {U₀ : Fin I.n → ℕ}


lemma reduce_second (a b x : ℤ) (ha : a ≠ 0) (h : (a.gcd b:ℤ) ∣ x) :
    ∃ r s : ℤ, a*r + b*s = x ∧ |s| ≤ |a| := by
  obtain ⟨u,rfl⟩ := h
  let t := b * (a.gcdB b * u / a)
  refine ⟨a.gcdA b*u+t,a.gcdB b*u % a,?_,?_⟩
  · rw [Int.gcd_eq_gcd_ab]
    unfold t
    rw [Int.emod_def]
    ring
  have hi := Int.emod_nonneg (a.gcdB b*u) ha
  rw [abs_of_nonneg hi]
  rw [← Int.natCast_natAbs]
  exact (Int.emod_lt _ ha).le

lemma solve {y : Pair} {k : ℕ} {x : ℤ} (hy : primitive N k y) (hn : 0 < N)
    (hz : y ∈ DG.square N) (hx : (y.1.gcd y.2:ℤ) ∣ x) :
    ∃ w : Pair, value y w = x ∧ |(w.2:ℝ)| ≤ N ∧
      |(w.1:ℝ)| * N ≤ k*(|(x:ℝ)|+(N:ℝ)^2) := by
  obtain ⟨r,s,he,hs⟩ := reduce_second _ _ _ (hy.ne hn) hx
  have hi : |(y.1:ℝ)| ≤ N := by exact_mod_cast in_band.mp (mem_product.mp hz).1
  have hj : |(y.2:ℝ)| ≤ N := by exact_mod_cast in_band.mp (mem_product.mp hz).2
  have ht : |(s:ℝ)| ≤ N := (show |(s:ℝ)| ≤ |(y.1:ℝ)| by exact_mod_cast hs).trans hi
  refine ⟨(r,s),he,ht,?_⟩
  have hl : (N:ℝ) ≤ |(y.1:ℝ)| * k := by
    simpa using (Nat.cast_le.mpr hy.1 : (N:ℝ) ≤ ((y.1.natAbs*k:ℕ):ℝ))
  have he' : (y.1:ℝ)*r = (x:ℝ)-y.2*s := by
    exact_mod_cast eq_sub_of_add_eq he
  apply (mul_le_mul_of_nonneg_left hl (abs_nonneg (r:ℝ))).trans
  change |(r:ℝ)| * _ ≤ _
  rw [mul_left_comm,mul_comm |(r:ℝ)|,mul_left_comm,← abs_mul,he']
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_mul,sq]
  exact add_le_add le_rfl (mul_le_mul hj ht (abs_nonneg _) (Nat.cast_nonneg _))

lemma inc_value (A : Axes m) (z : Pt m) (w : Pair) :
    ∑ j, z j * A.inc w j = value (A.get z) w := by
  simp [Axes.inc,Axes.get,DG.value,mul_add,sum_add_distrib]

lemma inc_cap (A : Axes m) (w : Pair) (h₁ : |(w.1:ℝ)| ≤ a) (h₂ : |(w.2:ℝ)| ≤ a) :
    ∀ j, |(A.inc w j:ℝ)| ≤ a := by
  intro j
  by_cases h : j = A.i
  · subst j
    simpa [Axes.inc,A.ne] using h₁
  by_cases h' : j = A.j
  · subst j
    simpa [Axes.inc,A.ne.symm] using h₂
  simpa [Axes.inc,h,h'] using (abs_nonneg _).trans h₁

end DF.Paths
end FourTerm
