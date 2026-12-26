module

public import FourTermBound.DVHuberLoss

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DG.Huber
variable {R x y z : ℝ}

variable {α ι : Type} {s : Finset α} {f g : α → ℝ} {δ : ℝ} {n : ℕ}

def expand (Y : Finset ι) (w : ι → ℝ) (v : ι → α → ℝ) (x : α) :=
  ∑ i ∈ Y, w i * v i x

lemma insert_term {Y : Finset ι} {w : ι → ℝ} {i : ι} {a : ℝ}
    (hw : ∀ j ∈ Y, |w j| ≤ (n:ℝ)) (ha : |a| ≤ 1) (v : ι → α → ℝ) :
    ∃ u : ι → ℝ, (∀ j ∈ insert i Y, |u j| ≤ (n:ℝ)+1) ∧
      ∀ x, expand (insert i Y) u v x = expand Y w v x + a * v i x := by
  let c := if i ∈ Y then w i else 0
  let u := Function.update w i (c+a)
  refine ⟨u,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj'
    · rw [show u j = c+a from Function.update_self _ _ _]
      have he : |c| ≤ n := by
        unfold c
        split
        next hh => exact hw _ hh
        rw [abs_zero]
        positivity
      exact (abs_add_le _ _).trans (add_le_add he ha)
    by_cases he : j = i
    · subst j
      simp only [u,Function.update_self,c,hj',ite_true]
      exact (abs_add_le _ _).trans (add_le_add (hw _ hj') ha)
    simp only [u,Function.update_of_ne he]
    exact (hw _ hj').trans (le_add_of_nonneg_right zero_le_one)
  intro x
  unfold expand
  by_cases hi : i ∈ Y
  · rw [insert_eq_of_mem hi]
    have he (j) : u j * v j x = w j * v j x + if i = j then a*v i x else 0 := by
      by_cases h : i = j
      · subst j; simp [u,c,hi,add_mul]
      simp [h,u,Function.update_of_ne (Ne.symm h)]
    simp only [he,sum_add_distrib,sum_ite_eq,hi,ite_true]
  rw [sum_insert hi,add_comm]
  congr 1
  · exact sum_congr rfl fun j hj => by
      rw [show u j = w j from Function.update_of_ne (by rintro rfl; contradiction) _ _]
  simp [u,c,hi]

end DG.Huber
end FourTerm
