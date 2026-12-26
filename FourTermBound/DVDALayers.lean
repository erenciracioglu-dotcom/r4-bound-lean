module

public import FourTermBound.DVDADiameter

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

variable {U S : Finset (G × G)} {k : ℕ}

lemma one_cut (C : Pairing G) (ha : A.Nonempty) :
    ∃ U ⊆ A, U.Nonempty ∧ (A.card:ℝ) ≤ 4225 * U.card ∧
      ((vertical U).card:ℝ) ≤ (3/4) * (vertical A).card := by
  obtain ⟨u,hu⟩ := detect C A
  obtain ⟨U,hs,hn,hc,hb⟩ := large_part (label C u) ha
  have hh : Small C u U (1/16) := fun _ hx _ hy => label_close (hc _ hx _ hy)
  refine ⟨U,hs,hn,?_,(Nat.cast_le.mpr (card_le_card (narrowed hh hs))).trans hu⟩
  rw [Fintype.card_prod,Fintype.card_fin,show (65:ℕ)*65 = 4225 from rfl,mul_comm] at hb
  exact_mod_cast hb

lemma iterate (C : Pairing G) (ha : A.Nonempty) (k : ℕ) :
    ∃ U ⊆ A, U.Nonempty ∧ (A.card:ℝ) ≤ 4225^k * U.card ∧
      ((vertical U).card:ℝ) ≤ (3/4)^k * (vertical A).card := by
  induction k with
  | zero => exact ⟨A,Subset.refl _,ha,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,hs,hp,hc,ht⟩ := ih
    obtain ⟨U,hu,hn,hl,hv⟩ := one_cut C hp
    refine ⟨U,hu.trans hs,hn,hc.trans ?_,hv.trans ?_⟩
    · rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)

end DG.Derivatives
end FourTerm
