module

public import FourTermBound.DVPacking
public import FourTermBound.DVForms

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Pack
open Grid
open scoped ComplexConjugate
variable {n : ℕ} {I : Box} {r : ℝ}

def amp (H t : ℝ) := max 1 (H*|residual t|)

lemma one (H t : ℝ) : 1 ≤ amp H t := le_max_left _ _
lemma pos (H t : ℝ) : 0 < amp H t := zero_lt_one.trans_le (one _ _)
lemma dist (H t : ℝ) : H * |residual t| ≤ amp H t := le_max_right _ _

lemma shift_Ico {a b : ℤ} (h : a ≤ b) (f : ℤ → ℂ) :
    (∑ i ∈ Ico a b, f (i+1)) - ∑ i ∈ Ico a b, f i = f b - f a := by
  have hs : insert a (Ico (a+1) (b+1)) = insert b (Ico a b) := by
    ext i
    simp only [mem_insert,mem_Ico]
    omega
  have he := congrArg (fun s : Finset ℤ => ∑ i ∈ s, f i) hs
  rw [sum_insert (by simp),sum_insert (by simp)] at he
  rw [sum_Ico_add']
  linear_combination he

theorem geometric {a b : ℤ} {H : ℕ} (hh : (Ico a b).card ≤ H) (t : ℝ) :
    ‖∑ i ∈ Ico a b, wave (t*i)‖ * amp H t ≤ H := by
  let f (i : ℤ) := wave (t*i)
  by_cases hab : a ≤ b
  · have h := shift_Ico hab f
    have he (i : ℤ) : f (i+1) = wave t * f i := by
      rw [show f (i+1) = wave (t*((i+1:ℤ):ℝ)) by rfl,Int.cast_add,Int.cast_one,
        mul_add,mul_one,add_comm,wave.add]
    simp_rw [he] at h
    rw [← mul_sum,← sub_one_mul] at h
    have h₁ := norm_sub_le (f b) (f a)
    rw [← h,norm_mul] at h₁
    have h₂ (i : ℤ) : ‖f i‖ = 1 := wave.norm _
    rw [h₂,h₂] at h₁
    change ‖∑ i ∈ Ico a b, f i‖ * _ ≤ _
    rw [amp,mul_max_of_nonneg _ _ (norm_nonneg _),max_le_iff,mul_one]
    constructor
    · apply (norm_sum_le _ _).trans
      simpa [h₂] using (Nat.cast_le.mpr hh : ((Ico a b).card:ℝ) ≤ H)
    · rw [mul_left_comm]
      apply mul_le_of_le_one_right (Nat.cast_nonneg _)
      linarith only [mul_le_mul_of_nonneg_right (wave.lower t)
        (norm_nonneg (∑ i ∈ Ico a b, f i)),h₁]
  · rw [Ico_eq_empty_of_le (le_of_not_ge hab),sum_empty,norm_zero,zero_mul]
    exact Nat.cast_nonneg _

def load (I : Box) (v : Vec I.n) := ∏ i, amp (I.H i) (v i)

theorem product_bound {a b : Fin I.n → ℤ} (h : ∀ i, (Ico (a i) (b i)).card ≤ I.H i)
    (c : ℝ) (v : Vec I.n) :
    ‖∑ t ∈ Fintype.piFinset (fun i => Ico (a i) (b i)), wave (form c v t)‖ *
      load I v ≤ I.sites.card := by
  simp only [form,wave.add,wave.sum,← mul_sum]
  rw [← prod_univ_sum (fun i => Ico (a i) (b i)) (fun i (j : ℤ) => wave (v i*j)),
    norm_mul,wave.norm,one_mul,norm_prod,load,← prod_mul_distrib,I.card,Nat.cast_prod]
  apply Smoothing.prod_mono
  · exact fun i => mul_nonneg (norm_nonneg _) (pos _ _).le
  exact fun i => geometric (h i) _

end Pack
end FourTerm
