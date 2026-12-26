module

public import FourTermBound.DVCZPair

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
variable {G I : Type} [Fintype G] [Fintype I]

namespace Law
variable {μ ν : Law G} {f g : G → ℝ} {v w : ℝ}

variable {U : Finset G} {τ : ℝ}

def Near (μ : Law G) (U : Finset G) (τ : ℝ) : Prop :=
  ∀ f : G → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    μ.mean f ≤ 2*ShiftRoth.avg U f + τ

lemma near (hu : U.Nonempty) (ht : 0 ≤ τ)
    (h₁ : ∀ x, μ.prob x ≤ 2/size U)
    (h₂ : ∀ x ∉ U, μ.prob x ≤ τ/size (univ : Finset G)) :
    Near μ U τ := by
  intro f hf hg
  let h : G → ℝ := fun x => if x ∈ U then 2/size U * f x else 0
  have hh (x) : μ.prob x * f x ≤ h x + τ/size (univ : Finset G) := by
    by_cases hx : x ∈ U
    · simp only [h,hx,ite_true]
      exact (mul_le_mul_of_nonneg_right (h₁ x) (hf _)).trans
        (le_add_of_nonneg_right (div_nonneg ht (size_nonneg _)))
    simp only [h,hx,ite_false,zero_add]
    exact (mul_le_of_le_one_right (μ.nn _) (hg _)).trans (h₂ _ hx)
  apply le_trans (sum_le_sum fun x _ => hh x)
  rw [sum_add_distrib,sum_size_mul,mul_div_cancel₀ _
    (size_pos.mpr (show (univ : Finset G).Nonempty from hu.mono (subset_univ U))).ne']
  have he : ∑ x, h x = 2*ShiftRoth.avg U f := by
    unfold h ShiftRoth.avg
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,div_mul_eq_mul_div,mul_div_assoc]
  exact (congrArg (· + τ) he).le

variable [AddCommGroup G]
lemma Near.pair (h : Near μ U τ) (hu : U.Nonempty)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, f x ≤ 1) :
    μ.pair.mean f ≤
      4*ShiftRoth.avg U (fun x => ShiftRoth.avg U (fun y => f (x-y)))+3*τ := by
  rw [pair_mean]
  have hh := h (fun x => ShiftRoth.avg U (fun y => f (x-y)))
    (fun _ => avg_nonneg fun _ _ => hf _) (fun _ => avg_upper hu fun _ _ => hg _)
  have hs := μ.mono (f:=fun x => μ.mean (fun y => f (x-y)))
    (g:=fun x => 2*ShiftRoth.avg U (fun y => f (x-y))+τ) fun x =>
    h _ (fun y => hf (x-y)) (fun y => hg (x-y))
  rw [add,left,const] at hs
  linarith only [hs,hh]

end Law
end CZ
end FourTerm
