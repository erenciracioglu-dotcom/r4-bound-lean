module

public import FourTermBound.DVPackEvent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {ι : Type}

lemma cost {x : ι → ℂ} {u : Finset ι} (hx : ∀ i ∈ u, ‖x i‖ ≤ exp a) :
    ‖∏ i ∈ u, x i‖ ≤ exp (u.card*a) := by
  rw [norm_prod,exp_nat_mul]
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) hx).trans_eq (prod_const _)

lemma prod_change {x y : ι → ℂ} {u : Finset ι} (ha : 0 ≤ a)
    (hx : ∀ i ∈ u, ‖x i‖ ≤ exp a) (hy : ∀ i ∈ u, ‖y i‖ ≤ exp a)
    (he : ∀ i ∈ u, ‖x i-y i‖ ≤ exp (-R)) :
    ‖(∏ i ∈ u, x i) - ∏ i ∈ u, y i‖ ≤ u.card * exp (u.card*a-R) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    have h₁ := ih (fun k hk => hx k (mem_insert_of_mem hk))
      (fun k hk => hy k (mem_insert_of_mem hk)) (fun k hk => he k (mem_insert_of_mem hk))
    have h₂ := cost (fun k hk => hy k (mem_insert_of_mem (s:=u) hk))
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    rw [show x i * (∏ k ∈ u, x k) - y i * (∏ k ∈ u, y k) =
      x i * ((∏ k ∈ u, x k)-(∏ k ∈ u, y k)) + (x i-y i)*(∏ k ∈ u, y k) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,add_mul (↑u.card) 1 (exp _),one_mul]
    apply add_le_add
    · apply (mul_le_mul (hx i (mem_insert_self _ _)) h₁ (norm_nonneg _) (exp_pos _).le).trans
      rw [mul_left_comm,← exp_add]
      exact le_of_eq (by ring_nf)
    apply (mul_le_mul (he i (mem_insert_self _ _)) h₂ (norm_nonneg _) (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_monotone (by linarith only [ha])

end Series
end Cubes
end FourTerm
