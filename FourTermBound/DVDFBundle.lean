module

public import FourTermBound.DVDFMarginal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {α β γ : Type} {s t u : Finset β} {x y : β} {z : β → α}
  {f g : (β → α) → ℝ} {M : ℝ} {i j : γ} {J : Finset γ}

variable [DecidableEq β] {μ : β → Measure α}

open Function
lemma off_agree (μ : β → Measure α) (s : Finset β) (f : (β → α) → ℝ)
    (z w : β → α) (hz : ∀ x, x ∉ s → z x = w x) : total μ s f z = total μ s f w := by
  induction s using Finset.induction_on generalizing z w with
  | empty =>
    rw [empty]
    exact congrArg f (funext fun a => hz a (notMem_empty _))
  | @insert x s hx ih =>
    rw [outer μ hx]
    apply sum_congr rfl
    intro a _
    apply congrArg (_ * ·)
    apply ih
    intro y hy
    by_cases he : y = x
    · subst y
      simp
    rw [update_of_ne he,update_of_ne he,hz _ (by simp [he,hy])]

variable [Fintype β] [DecidableEq γ] {v : γ → β}

def bundle (μ : β → Measure α) : Measure (β × α) where
  atoms := univ.biUnion (fun i => (μ i).atoms.image (Prod.mk i))
  mass p := (μ p.1).mass p.2
  pos := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (μ i).pos _ ha

lemma bundle_sum (μ : β → Measure α) (F : β × α → ℝ) :
    ∑ p ∈ (bundle μ).atoms, (bundle μ).mass p * F p =
      ∑ i, ∑ a ∈ (μ i).atoms, (μ i).mass a * F (i,a) := by
  unfold bundle
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [sum_image]
    exact fun _ _ _ _ h => (Prod.mk.inj h).2
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,he⟩ := mem_image.mp hj
  exact hij (Prod.mk.inj he).1.symm

def join (v : γ → β) (w : γ → α) (j : γ) := (v j,w j)

omit [DecidableEq β] [Fintype β] in
lemma update_join (v : γ → β) (w : γ → α) (j : γ) (a : α) :
    update (join v w) j (v j,a) = join v (update w j a) := by
  ext i <;> by_cases he : i = j <;> simp [he,join]

end DF.Tensor
end FourTerm
