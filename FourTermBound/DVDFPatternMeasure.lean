module

public import FourTermBound.DVDFPatterns
public import FourTermBound.DVDFSeparateLabels

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Function
namespace DF.Tensor
variable {ε β : Type} [Fintype ε] [DecidableEq ε] {ρ : ε → ε} {p : ε → β}

variable {α : Type} [Fintype β] [DecidableEq β] {μ : β → Measure α}
  {z : β → α} {W : (ε → β × α) → ℝ}

lemma positive {γ : Type} [DecidableEq γ] {ν : γ → Measure α}
    (J : Finset γ) {F : (γ → α) → ℝ} (h : ∀ w, 0 ≤ F w) (w : γ → α) :
    0 ≤ total ν J F w := by
  induction J using Finset.induction_on generalizing w with
  | empty => rw [empty]; exact h _
  | @insert i J hi ih =>
    rw [outer ν hi]
    exact sum_nonneg fun a ha => mul_nonneg ((ν i).pos _ ha) (ih _)

def readout (μ : β → Measure α) (z : β → α) (W : (ε → β × α) → ℝ) (p : ε → β) :=
  total μ univ (fun w => W (join p (w ∘ p))) z

def independent (μ : β → Measure α) (z : β → α) (ρ : ε → ε) (W : (ε → β × α) → ℝ)
    (v : ↥(blocks ρ) → β) :=
  total (μ ∘ v) univ (fun w => W (join v w ∘ block ρ)) (z ∘ v)

lemma regroup (hn : Normal μ) (h : pattern p = ρ) (z : β → α) (W : (ε → β × α) → ℝ) :
    readout μ z W p = independent μ z ρ W (labels ρ p) := by
  unfold independent
  rw [← mapped hn (labels_inj h) (s:=univ) (fun _ => mem_univ _)]
  unfold readout
  congr 1
  ext w
  apply congrArg W
  ext i <;> simp only [join,comp_apply] <;>
    rw [show labels ρ p (block ρ i) = p i from congrFun (labels_block h) i]

def group (β : Type) [Fintype β] (ρ : ε → ε) : Finset (ε → β) :=
  univ.filter (fun p => pattern p = ρ)

omit [DecidableEq β] in
lemma group_mem : p ∈ group β ρ ↔ pattern p = ρ := by simp [group]

lemma pattern_bound (hn : Normal μ) (hW : ∀ w, 0 ≤ W w)
    (ρ : ε → ε) (z : β → α) (w : ↥(blocks ρ) → β × α) :
    ∑ p ∈ group β ρ, readout μ z W p ≤
      total (fun _ => bundle μ) univ (fun v => W (v ∘ block ρ)) w := by
  rw [unbundle μ _ w (fun v => z ∘ v)]
  have he : ∑ p ∈ group β ρ, readout μ z W p =
      ∑ v ∈ (group β ρ).image (labels ρ), independent μ z ρ W v := by
    rw [sum_image]
    · exact sum_congr rfl fun p hp => regroup hn (group_mem.mp hp) z W
    exact fun _ hp _ hq h => labels_unique (group_mem.mp hp) (group_mem.mp hq) h
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => positive _ (fun _ => hW _) _)

end DF.Tensor
end FourTerm
