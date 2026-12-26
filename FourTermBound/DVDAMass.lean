module

public import FourTermBound.DVDAFourier
public import FourTermBound.DVDGCube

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

lemma pos (C : Pairing G) (f : G → ℂ) (x : G × G) : 0 ≤ intensity C f x := sq_nonneg _

lemma cap (C : Pairing G) (hf : ∀ x, ‖f x‖ ≤ 1) (x : G × G) :
    intensity C f x ≤ 1 := by
  apply pow_le_one₀ (norm_nonneg _)
  apply cavg.norm_le univ_nonempty
  intro v _
  rw [norm_mul,RCLike.norm_conj,C.norm,mul_one]
  exact diff_cap hf _ _

lemma column (C : Pairing G) (hf : ∀ x, ‖f x‖ ≤ 1) (x : G) :
    ∑ ξ, intensity C f (x,ξ) ≤ 1 := by
  simp only [intensity]
  rw [← C.parseval]
  exact avg.bound univ_nonempty fun y _ => pow_le_one₀ (norm_nonneg _) (diff_cap hf x y)

lemma mass (C : Pairing G) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ x, intensity C f x ≤ (Fintype.card G:ℝ) := by
  rw [Fintype.sum_prod_type]
  exact (sum_le_sum (s:=univ) fun x _ => column C hf x).trans_eq (by simp)

lemma fourth (C : Pairing G) (f : G → ℂ) : C.cube f * Fintype.card G =
    ∑ x, intensity C f x ^ 2 := by
  rw [Pairing.cube,avg,card_univ,div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_pos.ne'),
    Fintype.sum_prod_type]
  simp only [intensity,← pow_mul,show 2*2 = (4:ℕ) from rfl]

end DG.Derivatives
end FourTerm
