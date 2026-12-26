module

public import FourTermBound.DVDFLevelStep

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

def sectionSum (μ : β → Measure α) (F : (κ → β × α) → ℝ)
    (S : Finset κ) (z : κ → β × α) :=
  total (fun _ => bundle μ) S (fun w => F w^2) z

def Proper (μ : β → Measure α) (F : (κ → β × α) → ℝ) (R : ℝ) :=
  ∀ S : Finset κ, S ≠ univ → ∀ z, sectionSum μ F S z ≤ (R^(2*Fintype.card κ))^2

lemma closed_sections (h : Proper μ F R) (hr : 1 ≤ R) (hu : 0 ≤ U)
    (hz : κ → β × α) (he : sectionSum μ F univ hz = U^2) :
    SectionCap μ F (max U (R^(2*Fintype.card κ))) := by
  refine ⟨fun w => abs_nonneg _,fun i hi => (hi (mem_univ _)).elim,?_⟩
  intro S _ w
  simp only [sq_abs]
  change sectionSum μ F S w ≤ _
  by_cases hs : S = univ
  · subst S
    have hh : sectionSum μ F univ w = sectionSum μ F univ hz :=
      off_agree _ _ _ _ _ (fun i hi => (hi (mem_univ i)).elim)
    rw [hh,he]
    exact pow_le_pow_left₀ hu (le_max_left _ _) _
  exact (h S hs w).trans (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hr) _) (le_max_right _ _) _)

theorem proper_level (hn : Normal μ) (h : Centered μ F)
    (hs : Proper μ F R)
    (hk : 0 < Fintype.card κ) (hq : 0 < q) (he : Even q)
    (hr : 1 ≤ R) (hR : 12 * ((q*Fintype.card κ:ℕ):ℝ) ≤ R^2)
    (hc : Close μ ν X (q*Fintype.card κ) ε) (hf : Slots F L)
    (hε : ((Fintype.card β:ℝ)^(q*Fintype.card κ))*(ε*L^q) ≤ 1)
    (hw : ∀ z ∈ ν.atoms, 0 ≤ a z ∧ a z ≤ 4^q) (ha : mass ν a ≤ 1)
    (hz : κ → β × α)
    (hu : sectionSum μ F univ hz ≤ mass ν (fun x => a x*polynomial F (X x))) (z : β → α) :
    sectionSum μ F univ hz ≤ (R^(2*Fintype.card κ))^2 := by
  have hp : 0 ≤ sectionSum μ F univ hz := positive _ (fun w => sq_nonneg (F w)) _
  have hh := closed_sections hs hr (sqrt_nonneg _) hz (sq_sqrt hp).symm
  have ht := level_step hn h hh hk hq he hr hR hc hf hε hw ha ((sq_sqrt hp).le.trans hu) z
  exact (sq_sqrt hp).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) ht _)

end DF.Tensor
end FourTerm
