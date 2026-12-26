module

public import FourTermBound.DVDFChargeAtom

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

lemma on_atoms (μ : β → Measure α) (s : Finset β)
    (h : ∀ w, (∀ i ∈ s, w i ∈ (μ i).atoms) → f w ≤ g w) (z : β → α) :
    total μ s f z ≤ total μ s g z := by
  induction s using Finset.induction_on generalizing f g with
  | empty => simpa only [empty] using h z (by simp)
  | @insert x s hx ih =>
    rw [inner μ hx,inner μ hx]
    apply ih
    intro w hw
    apply sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_left _ ((μ x).pos _ ha)
    apply h
    intro i hi
    by_cases he : i = x
    · subst i
      rwa [update_self]
    rw [update_of_ne he]
    exact hw i ((mem_insert.mp hi).resolve_left he)

lemma tot_add (μ : β → Measure α) (s : Finset β) (f g : (β → α) → ℝ) (z : β → α) :
    total μ s (fun w => f w+g w) z = total μ s f z + total μ s g z := by
  induction s using Finset.induction_on generalizing z with
  | empty => rw [empty,empty,empty]
  | @insert i s hi ih => simp only [outer μ hi,one,ih,mul_add,sum_add_distrib]

lemma tot_sub (μ : β → Measure α) (s : Finset β) (f g : (β → α) → ℝ) (z : β → α) :
    total μ s (fun w => f w-g w) z = total μ s f z - total μ s g z := by
  induction s using Finset.induction_on generalizing z with
  | empty => rw [empty,empty,empty]
  | @insert i s hi ih => simp only [outer μ hi,one,ih,mul_sub,sum_sub_distrib]

lemma tot_right (μ : β → Measure α) (s : Finset β) (f : (β → α) → ℝ) (a : ℝ)
    (z : β → α) :
    total μ s (fun w => f w*a) z = total μ s f z * a := by
  simp only [mul_comm _ a,scale]

lemma envelope (h : ∀ i, Full (μ i)) (z : β → α) {C : ℝ}
    (hf : ∀ w, (∀ i ∈ s, w i ∈ (μ i).atoms) → f w ≤ g w*M+C)
    (hg : total μ s g z = 1) : total μ s f z ≤ M+C := by
  apply (on_atoms μ s hf z).trans
  rw [tot_add,tot_right,hg,constant (fun i => (h i).unit),one_mul]

variable [DecidableEq α] {Ω : Type} {X : Ω → β → α} {o : Ω}

lemma unit_cylinder (h : ∀ i, Full (μ i)) (ho : ∀ i ∈ s, X o i ∈ (μ i).atoms) (z : β → α) :
    total μ s (fun w => cylinder μ X s w o) z = 1 := by
  unfold cylinder
  simp_rw [spike_swap _ _ (X o _)]
  rw [factor_sum μ s (fun i => spike (μ i) (X o i))]
  exact prod_eq_one fun i hi => (h i).read_one (ho i hi)


end DF.Tensor
end FourTerm
