module

public import FourTermBound.DVDFMixProduct

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ : Type} [DecidableEq β] {s t : Finset β} {i j : β}
  {μ : β → Measure α} {ν : β → Measure δ} {K : β → δ → Measure α}
  {f : (β → α) → ℝ} {g : (β → δ) → ℝ} {c : ℝ} {z : β → α} {y : β → δ}

lemma one_bound (hi : i ∉ s) (hc : one μ i f = fun _ => 0)
    (hk : Contracts (μ i) (ν i) (K i) c)
    (z : β → α) (y : β → δ) :
    one ν i (fun w => mix K (insert i s) f z w ^ 2) y ≤
      c^2 * mass (μ i) (fun a => mix K s f (update z i a) y ^ 2) := by
  apply le_trans _ (hk _ (mix_center hi hc K z y))
  simp only [one,mix_step hi,mass,le_refl]

theorem product_contract
    (hc : ∀ i ∈ s, one μ i f = fun _ => 0)
    (hk : ∀ i ∈ s, Contracts (μ i) (ν i) (K i) c)
    (z : β → α) (y : β → δ) :
    total ν s (fun w => mix K s f z w ^ 2) y ≤
      (c^2)^s.card * total μ s (fun w => f w^2) z := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp only [empty,mix,card_empty,pow_zero,one_mul,le_refl]
  | @insert i s hi ih =>
    have ht a := ih (fun j hj => hc _ (mem_insert_of_mem hj))
      (fun j hj => hk _ (mem_insert_of_mem hj)) (update z i a)
    rw [inner ν hi]
    apply (mono ν s (one_bound hi (hc _ (mem_insert_self _ _)) (hk _ (mem_insert_self _ _)) z) y).trans
    rw [scale,total_mass ν s (μ i) (fun a w => mix K s f (update z i a) w ^ 2),
      card_insert_of_notMem hi,pow_succ' (c^2),mul_assoc,outer μ hi]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (mass_le _ (fun a _ => ht a)).trans
    rw [weight_move]
    exact le_rfl

theorem paired
    (hc : ∀ i ∈ s, one μ i f = fun _ => 0)
    (hk : ∀ i ∈ s, Contracts (μ i) (ν i) (K i) c)
    (hp : 0 < c) (z : β → α) (y : β → δ) (g : (β → δ) → ℝ) :
    |total ν s (fun w => mix K s f z w * g w) y| ≤
      c^s.card * (total μ s (fun w => f w^2) z + total ν s (fun w => g w^2) y)/2 := by
  let b := c^s.card
  have hb : 0 < b := pow_pos hp _
  have hh := product_contract hc hk z y
  have he := (abs_total ν s (fun w => mix K s f z w * g w) y)
  have hm (w) : (2*b) * |mix K s f z w * g w| ≤
      mix K s f z w ^ 2 + b^2*(g w)^2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|mix K s f z w| - b* |g w|),sq_abs (mix K s f z w),
      congrArg (fun t => b^2*t) (sq_abs (g w))]
  have hu := mono ν s hm y
  have hadd (s : Finset β) (x t : (β → δ) → ℝ) (w : β → δ) :
      total ν s (fun v => x v+t v) w = total ν s x w + total ν s t w := by
    induction s using Finset.induction_on generalizing w with
    | empty => simp [empty]
    | @insert i s hi ih =>
      simp only [outer ν hi,one,ih,mul_add,sum_add_distrib]
  rw [scale,hadd,scale] at hu
  have hd : (c^2)^s.card = b^2 := by unfold b; rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [hd] at hh
  apply le_of_mul_le_mul_left _ hb
  change b*_ ≤ b*(b*_/2)
  linarith only [mul_le_mul_of_nonneg_left he hb.le,hu,hh]

end DF.Tensor
end FourTerm
