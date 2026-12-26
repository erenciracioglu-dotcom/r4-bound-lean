module

public import FourTermBound.DVDFCylinderMerge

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

def part (X : Ω → β → α) (a : Ω → ℝ) (t : Finset β) (w : β → α) (x : Ω) :=
  if agrees X t w x then a x else 0

def left (X : Ω → β → α) (a : Ω → ℝ) (t : Finset β) (w : β → α) (x : Ω) :=
  if agrees X t w x then 0 else a x

def live (ν : Measure Ω) (a : Ω → ℝ) :=
  ν.atoms.filter (fun x => 0 < a x)

omit [DecidableEq α] [DecidableEq β] in
lemma separate (X : Ω → β → α) (a : Ω → ℝ) (t : Finset β) (w : β → α) (x : Ω) :
    a x = part X a t w x + left X a t w x := by
  unfold part left
  split <;> ring

omit [DecidableEq α] [DecidableEq β] in
lemma stays (ha : ∀ x ∈ ν.atoms, 0 ≤ a x ∧ a x ≤ 1) (X : Ω → β → α)
    (t : Finset β) (w : β → α) (x) (hx : x ∈ ν.atoms) :
    0 ≤ left X a t w x ∧ left X a t w x ≤ 1 := by
  unfold left
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact ha x hx

omit [DecidableEq β] in
lemma shrinks (h : 0 < amount μ ν X a t w) :
    (live ν (left X a t w)).card < (live ν a).card := by
  obtain ⟨x,hx,he,hp⟩ := select h
  apply card_lt_card
  constructor
  · intro y hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,by unfold left at ha; split at ha <;> linarith⟩
  intro hs
  have hh := (mem_filter.mp (hs (mem_filter.mpr ⟨hx,hp⟩))).2
  simp [left,he] at hh

omit [DecidableEq β] in
lemma factor_mass (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α)
    (a : Ω → ℝ) (t : Finset β) (w : β → α) :
    amount μ ν X a t w = (∏ i ∈ t, ((μ i).mass (w i))⁻¹ *
      (if w i ∈ (μ i).atoms then 1 else 0)) * mass ν (part X a t w) := by
  rw [exact_amount,← weight_move]
  apply congrArg (mass ν)
  ext x
  by_cases he : agrees X t w x
  · rw [part,ite_eq_left he,mul_comm]
    congr 1
    apply prod_congr rfl
    intro i hi
    rw [spike,he i hi]
    by_cases hw : w i ∈ (μ i).atoms <;> simp [hw]
  rw [part,ite_eq_right he,missed he,mul_zero,mul_zero]

end Peel
end DF.Tensor
end FourTerm
