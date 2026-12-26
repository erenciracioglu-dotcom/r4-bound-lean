module

public import FourTermBound.DVModes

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

lemma sum_cavg {α β : Type} (s : Finset α) (t : Finset β) (f : α → β → ℂ) :
    ∑ i ∈ s, cavg t (f i) = cavg t (fun j => ∑ i ∈ s, f i j) := by
  simp only [cavg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

lemma inversion (hp : ∀ i, 0 < M i) (z : Pt a)
    (hz : ∀ t ∈ U.support, ∀ i, |(R.products t-z) i| < M i)
    (Z : Vec k) (u : Pt k) (T : Vec d → ℂ) :
    (∑ m ∈ mesh M, term R U g M u T z Z m) =
    ((∏ i, M i : ℕ):ℂ) * cavg U.support (fun t =>
      if R.products t = z then T (g.X t) * wave (rowValue u (g.Z t+Z)) else 0) := by
  simp only [term,coeff,← cavg.mul_right]
  rw [sum_cavg,← cavg.mul]
  apply cavg.congr
  intro t ht
  have h (m : Pt a) :
      modeValue g u T t * wave (rowValue (R.products t) (freq M m)) *
        wave (rowValue u Z - rowValue z (freq M m)) =
      (T (g.X t) * wave (rowValue u (g.Z t+Z))) *
        wave (rowValue (R.products t-z) (freq M m)) := by
    rw [modeValue,row_sub,char_add,mul_assoc,mul_assoc,← wave.add,← wave.add,
      mul_assoc,← wave.add]
    congr 2
    ring
  simp_rw [h]
  rw [← mul_sum,orthogonal hp (hz t ht)]
  simp only [sub_eq_zero]
  split <;> simp [mul_comm]

def full (R : Blocks n a l) (U : Progressions n) (g : Orbit n d k) (M : Fin a → ℕ)
    (E : Expansion F b) (z : Pt a) (Z : Vec k) :=
  ∑ u ∈ E.rows, ∑ m ∈ mesh M, term R U g M u (E.T u) z Z m

lemma expand (hp : ∀ i, 0 < M i) (E : Expansion F b) (z : Pt a)
    (hz : ∀ t ∈ U.support, ∀ i, |(R.products t-z) i| < M i)
    (Z : Vec k) :
    full R U g M E z Z =
    ((∏ i, M i : ℕ):ℂ) * cavg U.support (fun t =>
      if R.products t = z then ∑ u ∈ E.rows,
        E.T u (g.X t) * wave (rowValue u (g.Z t+Z)) else 0) := by
  unfold full
  simp_rw [inversion hp z hz]
  rw [← mul_sum,sum_cavg]
  congr 1
  apply cavg.congr
  intro t _
  split <;> simp_all only [sum_const_zero]

lemma invert_error (hp : ∀ i, 0 < M i) (E : Expansion F b) (z : Pt a)
    (hz : ∀ t ∈ U.support, ∀ i, |(R.products t-z) i| < M i)
    (Z : Vec k) :
    ‖(profile (R.sample U F g) (∏ i, M i : ℕ) z Z:ℂ) - full R U g M E z Z‖ ≤
      ((∏ i, M i : ℕ):ℝ) * (((U.support.filter fun t => R.products t = z).card:ℝ) *
        exp (-(b^4)) / U.support.card) := by
  rw [expand hp E z hz Z,profile,Blocks.sample,Complex.ofReal_mul,Complex.ofReal_natCast,← cavg.cast,
    ← mul_sub,norm_mul,Complex.norm_natCast,← cavg.sub]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (cavg.norm_le_avg _ _).trans
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  apply avg.mono
  intro t _
  change ‖((if R.products t = z then g.translate F t Z else 0:ℝ):ℂ) - _‖ ≤ _
  by_cases h : R.products t = z
  · simp only [h,ite_true,Orbit.translate]
    exact E.approx (g.X t) (g.Z t+Z)
  · simp [h]

end DJ
end FourTerm
