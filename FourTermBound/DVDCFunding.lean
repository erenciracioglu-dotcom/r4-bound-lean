module

public import FourTermBound.DVDCInputs
public import FourTermBound.DVInverseSize

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

variable {x y z : Residue J} {a b : ℕ} {μ : Residue J → ℝ}

variable {H L : ℝ}

open DI DI.Cover
variable {D : ℕ} {g : Residue J → ℝ}

open Grid
variable {u v U φ : Residue J → ℝ} {χ : Residue J → ℂ} {p R A : ℝ}

variable {w : ℝ}

/-- Choose D after the constants of the positive comparisons.
The DC gain is ε/8 and the return margin is ε/32. -/
structure Paid (D : ℕ) (A H ε : ℝ) : Prop where
  large : 10^600 ≤ (D:ℝ)
  reserve : 800 ≤ ε*D
  fee : charge A H ≤ D
  scale : 10^150 ≤ H
  cost : 4 ≤ A
  pos : 0 < ε
  small : ε ≤ 1/4

theorem choose_ambient (hh : 10^150 ≤ H) (hA : 4 ≤ A) (he : 0 < ε) (he' : ε ≤ 1/4) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, Paid D A H ε := by
  obtain ⟨D₀,h₀⟩ := exists_nat_gt (max (max (10^600) (800/ε)) (charge A H))
  refine ⟨D₀,fun D hd => ?_⟩
  have hx := h₀.le.trans (Nat.cast_le.mpr hd)
  obtain ⟨ht,hf⟩ := max_le_iff.mp hx
  obtain ⟨hl,hs⟩ := max_le_iff.mp ht
  exact ⟨hl,(div_le_iff₀' he).mp hs,hf,hh,hA,he,he'⟩

namespace Paid
variable (h : Paid D A H ε)
include h

lemma plenty : 10^50 ≤ (D:ℝ) :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : (50:ℕ) ≤ 600)).trans h.large

lemma basic : 1000000 ≤ D := by
  have hn : (1000000:ℝ) ≤ D := le_trans (by norm_num) h.plenty
  exact_mod_cast hn

lemma funds : Funding D (ε/8) A H ε :=
  ⟨le_trans (by decide) h.basic,h.scale,h.cost,h.fee,by linarith only [h.pos],
    by linarith only,h.small⟩

lemma funds_linear : 96*(D:ℝ)⁻¹ ≤ ε/8 := by
  have hp : 0 < (D:ℝ) := lt_of_lt_of_le (by norm_num) h.plenty
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  linarith only [h.reserve]

lemma funds_square : 96*((D:ℝ)^2)⁻¹ ≤ ε/8 := by
  have hp : 1 ≤ (D:ℝ) := le_trans (by norm_num) h.plenty
  apply le_trans _ h.funds_linear
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 96)
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by linarith only [hp]) (le_self_pow₀ hp (by decide))

lemma ready : DI.Sample.Ready D (ε/8) := by
  refine ⟨h.basic,le_trans (by norm_num [Nat.factorial]) h.plenty,?_⟩
  have hp : 0 < (D:ℝ) := lt_of_lt_of_le (by norm_num) h.plenty
  rw [exp_neg]
  have hx : (D:ℝ) ≤ exp D := by linarith only [add_one_le_exp (D:ℝ)]
  have hu := one_div_le_one_div_of_le hp hx
  rw [one_div,one_div] at hu
  linarith only [hu,h.funds_linear,inv_pos.mpr hp]
end Paid

end DC
end FourTerm
