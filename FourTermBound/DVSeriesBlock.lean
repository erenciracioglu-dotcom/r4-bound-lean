module

public import FourTermBound.DVSeriesExpand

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

lemma joint {α β : Type} (s : Finset α) (t : Finset β) (f : α × β → ℂ) :
    cavg (s ×ˢ t) f = cavg s (fun i => cavg t (fun k => f (i,k))) := by
  simp only [cavg,sum_product,card_product,Nat.cast_mul,Complex.ofReal_mul,div_eq_mul_inv,← sum_mul]
  ring

lemma joint_pi {α β : Type} [Fintype α] [DecidableEq α] (s : α → Finset β) (f : α → β → ℂ) :
    cavg (Fintype.piFinset s) (fun x => ∏ i, f i (x i)) =
      ∏ i, cavg (s i) (f i) := by
  simp only [cavg,Fintype.card_piFinset,Nat.cast_prod,Complex.ofReal_prod,prod_div_distrib,
    prod_univ_sum]

abbrev Batch (j l : ℕ) := Col j × (Fin l → Col j × Col j)

structure Block (j l : ℕ) where
  base : Finset (Col j)
  left : Fin l → Finset (Col j)
  right : Fin l → Finset (Col j)

structure Test (j l : ℕ) where
  lin : Col j → ℂ
  x : Fin l → Col j → ℂ
  y : Fin l → Col j → ℂ
  lin_le : ∀ t, ‖lin t‖ ≤ 1
  x_le : ∀ i t, ‖x i t‖ ≤ 1
  y_le : ∀ i t, ‖y i t‖ ≤ 1

def Block.all (B : Block j l) : Finset (Batch j l) :=
  B.base ×ˢ Fintype.piFinset (fun i => B.left i ×ˢ B.right i)

def Test.weight (r : Test j l) (u : Batch j l) :=
  r.lin u.1 * ∏ i, r.x i (u.2 i).1 * r.y i (u.2 i).2

def linear (u : Col j) : Pos j → ℤ
  | .inl i => u i
  | .inr _ => 0

def poly (u : Batch j l) : Pos j → ℤ :=
  linear u.1 + ∑ i, productCol (u.2 i).1 (u.2 i).2

lemma Test.bound (r : Test j l) (u : Batch j l) : ‖r.weight u‖ ≤ 1 := by
  rw [weight,norm_mul,norm_prod]
  apply (mul_le_of_le_one_left (by positivity) (r.lin_le _)).trans
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (r.x_le i _)).trans (r.y_le i _)

end Series
end Cubes
end FourTerm
