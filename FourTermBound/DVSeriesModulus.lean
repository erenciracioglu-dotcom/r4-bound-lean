module

public import FourTermBound.DVSeriesMove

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
variable {j n l m q L : ℕ} {a b t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {ι : Type} [Fintype ι]

namespace Bundle
variable {P : Bundle ι j} {z x : Words ι j}

open scoped ComplexConjugate

namespace Priced
variable (p : P.Priced b)
include p

lemma number : (Fintype.card (Pos j):ℝ) ≤ 7 := by
  have hj := p.order
  exact_mod_cast (show Fintype.card (Pos j) ≤ 7 by interval_cases j <;> decide)

lemma denominator {d : ι → Pos j → ℕ}
    (hd : ∀ i k, (d i k:ℝ) ≤ exp (600*b^30)) :
    ((∏ i, ∏ k, d i k:ℕ):ℝ) ≤ exp (b^33) := by
  simp only [Nat.cast_prod]
  have he (i) := prod_le_prod₀ (s:=univ) (fun k _ => Nat.cast_nonneg _) (fun k _ => hd i k)
  apply (prod_le_prod₀ (fun i _ => prod_nonneg fun _ _ => Nat.cast_nonneg _) (fun i _ => he i)).trans
  rw [prod_const,card_univ,prod_const,card_univ,← exp_nat_mul,← exp_nat_mul]
  apply exp_monotone
  have hb := p.low
  apply (mul_le_mul p.dim (mul_le_mul_of_nonneg_right p.number (by positivity))
    (by positivity) (by positivity)).trans
  have h₂ : 4200 ≤ b^2 := (by norm_num : (4200:ℝ) ≤ 100^2).trans
    (pow_le_pow_left₀ (by norm_num) hb 2)
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ b^31 by positivity)]

lemma movement : Fintype.card ι*(Fintype.card (Pos j)*(8*exp (600*b^30))) ≤ exp (b^33) := by
  have hb := p.low
  apply (mul_le_mul p.dim (mul_le_mul_of_nonneg_right p.number (by positivity))
    (by positivity) (by positivity)).trans
  rw [show b*(7*(8*exp (600*b^30))) = b*(56*exp (600*b^30)) by ring]
  have h₁ : b ≤ exp b := by linarith only [add_one_le_exp b]
  apply (mul_le_mul h₁ (mul_le_mul_of_nonneg_right
    (show 56 ≤ exp b by linarith only [h₁,hb]) (exp_pos _).le) (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add]
  apply exp_monotone
  have h₂ : 602 ≤ b^3 := (by norm_num : (602:ℝ) ≤ 100^3).trans
    (pow_le_pow_left₀ (by norm_num) hb 3)
  nlinarith only [le_self_pow₀ (show 1 ≤ b by linarith) (by decide : (30:ℕ) ≠ 0),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ b^30 by positivity)]

theorem common (hs : ∀ i, 0 ≤ P.scale i) (hx : x ∈ P.indices (b^30)) :
    ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤ exp (b^33) ∧ P.Motion x Q (exp (b^33)) := by
  have hh (i k) := (p.data i).approx (x i) (Fintype.mem_piFinset.mp hx i) k
  unfold Approx at hh
  choose d n hp hd he using hh
  refine ⟨_,prod_pos fun i _ => prod_pos fun k _ => hp i k,p.denominator hd,?_⟩
  intro u v t ht hh hu
  exact (motion hs hp he u v t ht hh hu).trans (mul_le_mul_of_nonneg_right p.movement ht)

end Priced
end Bundle
end Series
end Cubes
end FourTerm
