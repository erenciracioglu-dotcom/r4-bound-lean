module

public import FourTermBound.DVDFPowerBound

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

variable {q k : ℕ} {L U R ε : ℝ} {Ω : Type} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}

def LocalTo (s : Finset β) (f : (β → α) → ℝ) :=
  ∀ v w, (∀ x ∈ s, v x = w x) → f v = f w

/-- Uniform additive accuracy for all bounded functions on the indicated
small sets of coordinates. The law on the full product can be singular. -/
def Close (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (k : ℕ) (ε : ℝ) :=
  ∀ s : Finset β, s.card ≤ k → ∀ f, LocalTo s f → ∀ L, (∀ z, |f z| ≤ L) → ∀ z,
    |mass ν (fun x => f (X x)) - total μ univ f z| ≤ ε*L

def Slots (F : (κ → β × α) → ℝ) (L : ℝ) := ∀ v w, |entry F v w| ≤ L

omit [DecidableEq κ] [Fintype κ] [Fintype β] [DecidableEq β] in
lemma Slots.product (h : Slots F L) (p : Fin q × κ → β) (w : β → α) :
    |copies F (join p (w ∘ p))| ≤ L^q := by
  rw [copies,abs_prod]
  apply (Finset.prod_le_prod₀ (g:=fun _ => L) (fun i _ => abs_nonneg _)
    (fun i _ => h (row p i) w)).trans
  rw [prod_const,card_univ,Fintype.card_fin]

omit [Fintype β] [DecidableEq κ] in
lemma locality (F : (κ → β × α) → ℝ) (p : Fin q × κ → β) :
    LocalTo (univ.image p) (fun w => copies F (join p (w ∘ p))) := by
  intro v w he
  have ht : v ∘ p = w ∘ p := funext fun i => he _ (mem_image_of_mem _ (mem_univ i))
  dsimp only
  rw [ht]

lemma Close.power (h : Close μ ν X (q*Fintype.card κ) ε) (hf : Slots F L) (z : β → α) :
    |mass ν (fun x => polynomial F (X x)^q) - total μ univ (fun w => polynomial F w^q) z| ≤
      ((Fintype.card β:ℝ)^(q*Fintype.card κ))*(ε*L^q) := by
  have hh (p : Fin q × κ → β) := h (univ.image p)
    (by simpa only [card_univ,Fintype.card_prod,Fintype.card_fin] using
      (card_image_le (s:=univ) (f:=p))) _ (locality F p) _ (hf.product p) z
  rw [expansion]
  have he : mass ν (fun x => polynomial F (X x)^q) =
      ∑ p : Fin q × κ → β, mass ν (fun x => copies F (join p (X x ∘ p))) := by
    simp only [mass,expand_power,mul_sum]
    rw [sum_comm]
  rw [he,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ (fun p _ => hh p)).trans
  rw [nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow]

end DF.Tensor
end FourTerm
