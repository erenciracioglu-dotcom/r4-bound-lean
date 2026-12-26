module

public import FourTermBound.DVFiberProduct

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

variable {E : α → ℝ} {D : β → ℝ} {Y a δ : ℝ} {w : α → ℤ}
  {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}

variable {M : Matrix α α ℝ} {N N' : Matrix α β ℝ} {y y' : α → ℝ} {t t' : β → ℝ}

omit [Fintype β] in
lemma cost {x : β → ℝ} {u : Finset β} (hx : ∀ i ∈ u, |x i| ≤ exp a) :
    |∏ i ∈ u, x i| ≤ exp (u.card*a) := by
  rw [abs_prod,exp_nat_mul]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) hx).trans_eq (prod_const _)

omit [Fintype β] in
lemma prod_move {x y : β → ℝ} {u : Finset β} (hδ : 0 ≤ δ)
    (hx : ∀ i ∈ u, |x i| ≤ exp a) (hy : ∀ i ∈ u, |y i| ≤ exp a)
    (he : ∀ i ∈ u, |x i-y i| ≤ exp a * δ) :
    |(∏ i ∈ u, x i) - ∏ i ∈ u, y i| ≤ u.card * exp (u.card*a) * δ := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    have h₁ := ih (fun k hk => hx k (mem_insert_of_mem hk))
      (fun k hk => hy k (mem_insert_of_mem hk)) (fun k hk => he k (mem_insert_of_mem hk))
    have h₂ := cost (fun k hk => hy k (mem_insert_of_mem (s:=u) hk))
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    rw [show x i * (∏ k ∈ u, x k) - y i * (∏ k ∈ u, y k) =
      x i * ((∏ k ∈ u, x k)-(∏ k ∈ u, y k)) + (x i-y i)*(∏ k ∈ u, y k) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add
      (mul_le_mul (hx i (mem_insert_self _ _)) h₁ (abs_nonneg _) (exp_pos _).le)
      (mul_le_mul (he i (mem_insert_self _ _)) h₂ (abs_nonneg _) (by positivity))).trans_eq
    rw [add_mul (↑u.card) 1 a,one_mul,exp_add]
    ring

lemma Shape.bound (h : Shape g a) (t : β → ℝ) :
    |density g t| ≤ exp (Fintype.card β*a) := by
  rw [← card_univ]
  exact cost fun i _ => h.cap i _

lemma count_exp (n : ℕ) (ha : 1 ≤ a) : (n:ℝ) ≤ exp (n*a) := by
  nlinarith only [add_one_le_exp (n*a),mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) n)]

lemma Shape.move (h : Shape g a) (ha : 1 ≤ a) (hδ : 0 ≤ δ)
    (ht : ∀ i, |t i-t' i| ≤ δ) :
    |density g t-density g t'| ≤ exp (2*Fintype.card β*a) * δ := by
  apply (prod_move (x:=fun i => g i (t i)) (y:=fun i => g i (t' i)) (u:=univ) hδ
    (fun _ _ => h.cap _ _) (fun _ _ => h.cap _ _) (fun i _ => (h.lip i _ _).trans
      (mul_le_mul_of_nonneg_left (ht i) (exp_pos _).le))).trans
  rw [card_univ]
  apply mul_le_mul_of_nonneg_right _ hδ
  apply (mul_le_mul_of_nonneg_right (count_exp _ ha) (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

end FiberSum
end FourTerm
