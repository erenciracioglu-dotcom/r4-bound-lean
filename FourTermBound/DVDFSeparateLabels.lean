module

public import FourTermBound.DVDFBundle

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {α β γ : Type} {s t u : Finset β} {x y : β} {z : β → α}
  {f g : (β → α) → ℝ} {M : ℝ} {i j : γ} {J : Finset γ}

variable [DecidableEq β] {μ : β → Measure α}

open Function
variable [Fintype β] [DecidableEq γ] {v : γ → β}

omit [DecidableEq β] [Fintype β] in
lemma zero_else {δ : Type} (m : γ → Measure δ) (f : (γ → δ) → ℝ)
    (p : δ → Prop) (hi : i ∉ J) (hf : ∀ z, p (z i) → f z = 0)
    (z : γ → δ) (hz : p (z i)) : total m J f z = 0 := by
  induction J using Finset.induction_on generalizing z with
  | empty => rw [empty,hf z hz]
  | @insert j J hj ih =>
    simp only [mem_insert,not_or] at hi
    rw [outer m hj]
    exact sum_eq_zero fun a _ => by
      rw [ih hi.2 _ (by rw [update_of_ne hi.1]; exact hz),mul_zero]

def pick (v : γ → β) (F : (γ → β × α) → ℝ) (w : γ → β × α) :=
  if Prod.fst ∘ w = v then F w else 0

lemma separate (μ : β → Measure α) (J : Finset γ) (v : γ → β)
    (F : (γ → β × α) → ℝ) (w : γ → α) :
    total (fun _ => bundle μ) J (pick v F) (join v w) =
      total (μ ∘ v) J (fun z => F (join v z)) w := by
  induction J using Finset.induction_on generalizing w with
  | empty =>
    rw [empty,empty,pick,ite_eq_left (show Prod.fst ∘ join v w = v from rfl)]
  | @insert i J hi ih =>
    rw [outer _ hi,outer _ hi,one,bundle_sum,sum_eq_single (v i)]
    · simp only [one,update_join,ih,comp_apply]
    · intro x _ hne
      apply sum_eq_zero
      intro a _
      apply mul_eq_zero_of_right
      apply zero_else _ _ (fun p => p.1 ≠ v i) hi
      · intro z hz
        exact ite_eq_right fun he : Prod.fst ∘ z = v => hz (congrFun he i)
      simpa only [update_self] using hne
    exact fun h => (h (mem_univ _)).elim

lemma unbundle [Fintype γ] (μ : β → Measure α) (F : (γ → β × α) → ℝ)
    (w : γ → β × α) (z : (γ → β) → γ → α) :
    total (fun _ => bundle μ) univ F w =
      ∑ v : γ → β, total (μ ∘ v) univ (fun u => F (join v u)) (z v) := by
  have he : F = fun u => ∑ v : γ → β, pick v F u := by
    ext u
    rw [sum_eq_single (Prod.fst ∘ u)]
    · rw [pick,ite_eq_left rfl]
    · exact fun v _ hv => ite_eq_right hv.symm
    exact fun h => (h (mem_univ _)).elim
  conv_lhs => rw [he,linear]
  refine sum_congr rfl fun v _ => Eq.trans ?_ (separate μ univ v F (z v))
  exact off_agree _ _ _ _ _ (fun i hi => (hi (mem_univ i)).elim)

end DF.Tensor
end FourTerm
