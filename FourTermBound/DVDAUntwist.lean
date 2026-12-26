module

public import FourTermBound.DVDATranslate
public import FourTermBound.DVDASkewMoment

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Skew
variable {G : Type} [AddCommGroup G] {A B D : Finset G} {a b c : G → ℂ}
  {x y w z : G} {L t : ℝ}

variable (K : Form G)

lemma mass (hd : Domain B D c) (a : G → ℂ) :
    ∑ y ∈ D, ‖projection K B a c y‖^2 ≤ ∑ z ∈ D, ‖moment K B (dual K a c z)‖ := by
  have he := congrArg norm (identity K hd a)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _)] at he
  exact he.trans_le (norm_sum_le _ _)

/-- Removing the alternating phase using a finite average of translates. -/
theorem untwist (hd : Domain B D c) (ha : UnitOn B a) (hb : UnitOn B b)
    (hc : ∀ x, ‖c x‖ ≤ 1) (hf : Flat B c L) :
    ‖twist K B a b c‖^3 ≤ (B.card:ℝ) * (D.card:ℝ)^3 * L := by
  have ht := (square K hd hb a).trans (mul_le_mul_of_nonneg_left (mass K hd a)
    (Nat.cast_nonneg _))
  rw [show ‖twist K B a b c‖^3 = ‖twist K B a b c‖ * ‖twist K B a b c‖^2 by ring]
  apply (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans
  rw [mul_left_comm, mul_sum]
  have hh := sum_le_sum (s:=D) fun z _ =>
    product_bound K hd ha hb (dual_cap K ha hc z) hf
  rw [sum_const,nsmul_eq_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg B.card)).trans_eq (by ring)

end DG.Skew
end FourTerm
