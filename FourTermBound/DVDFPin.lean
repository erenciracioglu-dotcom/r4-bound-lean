module

public import FourTermBound.DVDFPeeling
public import FourTermBound.DVDFMixProduct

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

variable [Fintype β] {f : (β → α) → ℝ}

/-- Keep the same ambient label type. Coordinates that have been observed
are now singletons under the conditional product. -/
def atom (x : α) : Measure α where
  atoms := {x}
  mass _ := 1
  pos _ _ := zero_le_one

def pin (μ : β → Measure α) (t : Finset β) (w : β → α) (i : β) :=
  if i ∈ t then atom (w i) else μ i

omit [Fintype β] [DecidableEq α] in
lemma pin_full (h : ∀ i, Full (μ i)) (t : Finset β) (w : β → α) :
    ∀ i, Full (pin μ t w i) := by
  intro i
  rw [pin]
  split
  · exact ⟨by simp [atom],fun _ _ => zero_lt_one⟩
  exact h i

omit [Fintype β] [DecidableEq α] in
lemma pin_twice (μ : β → Measure α) (t : Finset β) (i : β) (w : β → α) :
    pin (pin μ {i} w) t w = pin μ (insert i t) w := by
  ext j
  by_cases ht : j ∈ t <;> simp [pin,ht]

lemma pin_one (h : ∀ i, Full (μ i)) (i : β) (w : β → α) (hw : w i ∈ (μ i).atoms)
    (f : (β → α) → ℝ) (z : β → α) :
    total μ univ (fun y => f y*spike (μ i) (w i) (y i)) z =
      total (pin μ {i} w) univ f z := by
  have he : one μ i (fun y => f y*spike (μ i) (w i) (y i)) = one (pin μ {i} w) i f := by
    ext y
    have hh := (h i).spike_read hw (fun b => f (update y i b))
    simp only [mass] at hh
    simp only [one,pin,mem_singleton,ite_true,atom,update_self,sum_singleton,one_mul]
    simp_rw [mul_comm (f (update y i _))]
    exact hh
  have hh : ∀ j ∈ univ.erase i, μ j = pin μ {i} w j := fun j hj => by
    simp [pin,(mem_erase.mp hj).1]
  have ht (m : β → Measure α) (f : (β → α) → ℝ) :
      total m univ f = total m (univ.erase i) (one m i f) := by
    simpa only [insert_erase (mem_univ i)] using inner m (notMem_erase i univ) f
  rw [ht μ,ht (pin μ {i} w),he,Tensor.total_agree hh]

lemma pin_total (h : ∀ i, Full (μ i)) (hw : ∀ i ∈ t, w i ∈ (μ i).atoms)
    (f : (β → α) → ℝ) (z : β → α) :
    total μ univ (fun y => f y*cylinder μ id t w y) z =
      total (pin μ t w) univ f z := by
  induction t using Finset.induction_on generalizing μ with
  | empty =>
    have ht : pin μ ∅ w = μ := by ext i; simp [pin]
    simp only [cylinder,prod_empty,mul_one,ht]
  | @insert i t hi ih =>
    have ht j (hj : j ∈ t) : pin μ {i} w j = μ j := by
      simp [pin,show j ≠ i from fun he => hi (he ▸ hj)]
    have hh y : f y*cylinder μ id (insert i t) w y =
        f y*cylinder (pin μ {i} w) id t w y * spike (μ i) (w i) (y i) := by
      rw [cylinder,prod_insert hi,cylinder,mul_assoc,mul_comm (spike _ _ _)]
      rw [prod_congr (s₁:=t) rfl (fun j hj =>
        congrArg (fun m => spike m (w j) (id y j)) (ht j hj))]
      rfl
    simp_rw [hh]
    rw [pin_one h i w (hw i (mem_insert_self _ _)),ih (pin_full h _ _) (fun j hj => by
      rw [ht j hj]; exact hw j (mem_insert_of_mem hj)),pin_twice]

end Peel
end DF.Tensor
end FourTerm
