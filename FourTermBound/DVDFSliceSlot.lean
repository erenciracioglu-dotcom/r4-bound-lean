module

public import FourTermBound.DVDFRemoveSlot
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

variable [Fintype κ] [DecidableEq κ] {H : (κ → β) → Prop}

def legal (s : Finset β) (H : (κ → β) → Prop) : Prop :=
  ∀ v, H v → Injective v ∧ ∀ j, v j ∈ s

def fixLabel (H : (κ → β) → Prop) (j : κ) (i : β) (v : Rest j → β) :=
  H (put j i v)

omit [DecidableEq α] in
lemma legal.rest (h : legal s H) (j : κ) (i : β) :
    legal (s.erase i) (fixLabel H j i) := by
  intro v hv
  obtain ⟨ha,hb⟩ := h _ hv
  constructor
  · intro x y he
    apply Subtype.ext
    apply ha
    rw [put_other,put_other,he]
  intro x
  apply mem_erase.mpr
  rw [← put_other j i v x]
  refine ⟨?_,hb _⟩
  exact fun ht => (mem_erase.mp x.property).1 (ha (ht.trans (put_self _ _ _).symm))

omit [DecidableEq β] in
lemma feature_put (μ : β → Measure α) (j : κ) (i : β) (b : α) (v : Rest j → β)
    (u : Rest j → α) (z : β → α) :
    feature μ (put j i v) z (put j b u) =
      kernel (μ i) (z i) b * feature μ v z u := by
  rw [feature,put_prod j]
  simp only [put_self,put_other,feature]

omit [DecidableEq β] in
lemma coeff_put (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (j : κ) (i : β) (b : α) (v : Rest j → β) (u : Rest j → α) :
    coeff μ ν X a (put j i v) (put j b u) =
      3*coeff μ ν X (freeze μ X a i b) v u := by
  simp only [coeff,feature_put,mass,freeze,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq β] in
lemma array_put (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α)
    (a : Ω → ℝ) (H : (κ → β) → Prop) (j : κ) (p : β × α) (w : Rest j → β × α) :
    array μ ν X a H (put j p w) =
      3*array μ ν X (freeze μ X a p.1 p.2) (fixLabel H j p.1) w := by
  simp only [array,put_map,coeff_put,fixLabel]
  by_cases he : H (put j p.1 (Prod.fst ∘ w)) <;> simp [he]

end DF.Tensor
end FourTerm
