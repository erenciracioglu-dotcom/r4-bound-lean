module

public import FourTermBound.DVDAGraph
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

open scoped Pointwise

lemma Network.double (h : Network C f r A) :
    r^18 * (A-A).card ≤ A.card := by
  rw [show 18 = 3+15 from rfl,pow_add,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h.diff (pow_nonneg h.positive.le _)).trans h.size

lemma Network.ratio (h : Network C f r A) :
    ((A-A).card:ℝ)/A.card ≤ (r^18)⁻¹ := by
  have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr h.nonempty
  rw [div_le_iff₀ hp,le_inv_mul_iff₀ (pow_pos h.positive 18)]
  exact h.double

lemma Network.mixed (h : Network C f r A) (m n : ℕ) :
    ((m • A - n • A).card:ℝ) ≤ ((r^18)⁻¹)^(m+n)*A.card := by
  have he := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A m n)
  simp only [NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_div,NNRat.cast_natCast] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h.ratio _) (Nat.cast_nonneg _))

lemma Network.sums (h : Network C f r A) (m : ℕ) :
    ((m • A).card:ℝ) ≤ ((r^18)⁻¹)^m*A.card := by
  have he := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub h.nonempty A m)
  simp only [NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_div,NNRat.cast_natCast] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h.ratio _) (Nat.cast_nonneg _))

end DG.Derivatives
end FourTerm
