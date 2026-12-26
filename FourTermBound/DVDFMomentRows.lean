module

public import FourTermBound.DVDFSingleton
public import FourTermBound.DVDFContraction
public import FourTermBound.DVDFPatternMeasure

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

def entry (F : (κ → β × α) → ℝ) (v : κ → β) (z : β → α) := F (join v (z ∘ v))

structure Centered (μ : β → Measure α) (F : (κ → β × α) → ℝ) : Prop where
  repeated : ∀ v, ¬Injective v → ∀ z, entry F v z = 0
  zero : ∀ v i z, one μ (v i) (entry F v) z = 0

omit [DecidableEq κ] [Fintype β] in
lemma skip_entry (F : (κ → β × α) → ℝ) (v : κ → β) (x : β) (hx : x ∉ univ.image v)
    (w : β → α) (a : α) : entry F v (update w x a) = entry F v w := by
  have hh : update w x a ∘ v = w ∘ v := by
    ext i
    exact update_of_ne (show v i ≠ x from fun he => hx (mem_image.mpr ⟨i,mem_univ _,he⟩)) _ _
  rw [entry,entry,hh]

def row {δ : Type} (p : γ × κ → δ) (i : γ) (j : κ) := p (i,j)

variable [Fintype γ] [DecidableEq γ]
  {p : γ × κ → β} {ρ : γ × κ → γ × κ}

def copies (F : (κ → β × α) → ℝ) (w : γ × κ → β × α) := ∏ i, F (row w i)

omit [DecidableEq κ] [Fintype κ] [DecidableEq γ] in
lemma evaluate (μ : β → Measure α) (z : β → α) (F : (κ → β × α) → ℝ) (p : γ × κ → β) :
    readout μ z (copies F) p =
      total μ univ (fun w => ∏ i, entry F (row p i) w) z := rfl

omit [DecidableEq κ] [DecidableEq γ] [Fintype κ] in
lemma Centered.distinct (h : Centered μ F) (he : readout μ z (copies F) p ≠ 0) (i : γ) :
    Injective (row p i) := by
  by_contra hn
  apply he
  rw [evaluate]
  apply Eq.trans _ (zero_total μ univ z)
  refine congrFun (congrArg (total μ univ) (funext fun w => ?_)) z
  exact prod_eq_zero (mem_univ i) (h.repeated _ hn w)

omit [DecidableEq κ] in
lemma Centered.another (h : Centered μ F) (he : readout μ z (copies F) p ≠ 0) (i : γ) (j : κ) :
    ∃ k, k ≠ i ∧ ∃ l, p (k,l) = p (i,j) := by
  rw [evaluate] at he
  have hc (a : γ) (_ : a ∈ univ) x (hx : x ∈ univ.image (row p a)) :
      ∀ w, one μ x (entry F (row p a)) w = 0 := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact h.zero (row p a) b
  obtain ⟨k,_,hk,ht⟩ := essential (fun a _ => subset_univ (univ.image (row p a))) hc
    (fun a _ => skip_entry F (row p a)) he (mem_univ i) (mem_image_of_mem _ (mem_univ j))
  obtain ⟨l,_,hl⟩ := mem_image.mp ht
  exact ⟨k,hk,l,hl⟩

end DF.Tensor
end FourTerm
