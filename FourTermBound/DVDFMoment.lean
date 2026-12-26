module

public import FourTermBound.DVDFMomentOne

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ γ : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
  {μ : β → Measure α} {F : (κ → β × α) → ℝ} {M : ℝ} {z : β → α}

def polynomial (F : (κ → β × α) → ℝ) (z : β → α) :=
  ∑ v, entry F v z

omit [DecidableEq β] in
lemma expand_power (q : ℕ) (F : (κ → β × α) → ℝ) (z : β → α) :
    polynomial F z ^ q =
      ∑ p : Fin q × κ → β, copies F (join p (z ∘ p)) := by
  have hh := Fintype.prod_sum (κ:=fun _ : Fin q => κ → β)
    (fun (_ : Fin q) (v : κ → β) => entry F v z)
  rw [prod_const,card_univ,Fintype.card_fin] at hh
  apply hh.trans
  exact Fintype.sum_equiv (Equiv.curry (Fin q) κ β).symm _ _ (fun _ => rfl)

lemma expansion (q : ℕ) (μ : β → Measure α) (F : (κ → β × α) → ℝ) (z : β → α) :
    total μ univ (fun w => polynomial F w ^ q) z =
      ∑ p : Fin q × κ → β, readout μ z (copies F) p := by
  simp_rw [expand_power]
  exact linear μ univ univ (fun p w => copies F (join p (w ∘ p))) z

/-- Moment estimate from DF §2. Here q is arbitrary and k is the
number of slots. The estimate is useful with even q. -/
theorem moment (hn : Normal μ) (h : Centered μ F) (hs : SectionCap μ F M)
    (hM : 0 ≤ M) (q : ℕ) (z : β → α) :
    total μ univ (fun w => polynomial F w ^ q) z ≤
      (((q * Fintype.card κ : ℕ) : ℝ) ^ Fintype.card κ * M) ^ q := by
  rw [expansion,← sum_fiberwise _ pattern]
  apply (sum_le_card_nsmul _ _ _ (fun ρ _ => estimate_one hn h hs hM ρ z)).trans
  rw [nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_pow,mul_pow,← pow_mul,Nat.mul_comm q (Fintype.card κ)]

end DF.Tensor
end FourTerm
