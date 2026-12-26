module

public import FourTermBound.DVDNSpatial

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

def cancel (k : Fin n → ℤ) : Draw n :=
  fun i j => (if i = j then (n:ℤ)*k i else 0) - k i

theorem balanced (δ : Fin n → ℝ) (k : Fin n → ℤ) :
    (spatial δ (cancel k) 0).mulVec 1 = 0 := by
  funext i
  simp only [Matrix.mulVec,dotProduct,spatial,Matrix.of_apply,Pi.one_apply,Pi.zero_apply,
    add_zero,mul_one,← mul_sum,← Int.cast_sum,cancel,sum_sub_distrib,
    sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sub_self,Int.cast_zero,mul_zero]

/-- Counterexample to the asserted support-wise invertibility in DN §2.
All entries are strictly interior choices of the two integer uniforms. -/
theorem singular (ht : 0 < τ) (hn : 512 ≤ n) (hp : ∀ i, 0 < δ i)
    (hm : ∀ i, (n:ℝ)*δ i ≤ jitter τ n) :
    ∃ X Y, Inside τ (old τ n) δ X Y ∧ (spatial δ X Y).det = 0 := by
  choose k h₀ h₁ h₂ using fun i => weight ht hn (hp i) (hm i)
  refine ⟨cancel k,0,?_,Matrix.exists_mulVec_eq_zero_iff.mp ⟨1,?_,balanced δ k⟩⟩
  · intro i j
    constructor
    · by_cases hij : i = j
      · subst j
        simp only [cancel,ite_true,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
        convert h₂ i using 2
        ring
      · simp only [cancel,ite_eq_right hij,zero_sub,Int.cast_neg,mul_neg,
          sub_zero,abs_neg,abs_of_nonneg (h₀ i)]
        exact h₁ i
    · simpa using jitter_pos (n:=n) ht
  · intro he
    have hf := congrFun he ⟨0,by omega⟩
    norm_num at hf

end DN
end FourTerm
