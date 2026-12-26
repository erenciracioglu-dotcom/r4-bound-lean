module

public import FourTermBound.DVDFCylinder

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ Ω : Type} [DecidableEq α] [DecidableEq β]
  {μ : β → Measure α} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}
  {s t : Finset β} {i : β} {k q : ℕ} {C L R ε : ℝ}

namespace Peel
variable {u : Finset β} {w y z : β → α} {x : Ω} {r j : ℕ} {B M : ℝ}

def agrees (X : Ω → β → α) (t : Finset β) (w : β → α) (x : Ω) :=
  ∀ i ∈ t, X x i = w i

def restricted (ν : Measure Ω) (μ : β → Measure α) (X : Ω → β → α)
    (t : Finset β) (w : β → α) : Measure Ω where
  atoms := ν.atoms
  mass x := ν.mass x * cylinder μ X t w x
  pos := fun x hx => mul_nonneg (ν.pos x hx) (prod_nonneg fun _ _ => spike_pos _ _ _)

def amount (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (t : Finset β) (w : β → α) := mass (restricted ν μ X t w) a

omit [DecidableEq β] in
lemma exact_amount (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (t : Finset β) (w : β → α) :
    amount μ ν X a t w = mass ν (fun x => a x*cylinder μ X t w x) := by
  simp only [amount,restricted,mass]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq β] in
lemma amount_empty (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (w : β → α) : amount μ ν X a ∅ w = mass ν a := by
  simp only [exact_amount,cylinder,prod_empty,mul_one]

omit [DecidableEq β] in
lemma depend (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (h : ∀ i ∈ t, w i = y i) : amount μ ν X a t w = amount μ ν X a t y := by
  rw [exact_amount,exact_amount]
  exact congrArg (mass ν) (funext fun _ => congrArg (_ * ·)
    (prod_congr rfl fun i hi => by rw [h i hi]))

omit [DecidableEq β] in
lemma missed (h : ¬agrees X t w x) (μ : β → Measure α) :
    cylinder μ X t w x = 0 := by
  unfold agrees at h
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  exact prod_eq_zero hi (by simp [spike,he])

omit [DecidableEq β] in
lemma select (h : 0 < amount μ ν X a t w) :
    ∃ x ∈ ν.atoms, agrees X t w x ∧ 0 < a x := by
  obtain ⟨x,hx,he⟩ := sum_pos_select h
  have hp := (restricted ν μ X t w).pos x hx
  refine ⟨x,hx,?_,pos_of_mul_pos_right he hp⟩
  by_contra hh
  simp only [restricted,missed hh,mul_zero,zero_mul,lt_self_iff_false] at he

end Peel
end DF.Tensor
end FourTerm
