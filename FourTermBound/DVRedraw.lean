module

public import FourTermBound.DVRefresh

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace avg
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def reset (x : ι → κ → α) (i : ι) (j : κ) (z : α) :=
  Function.update x i (Function.update (x i) j z)

def rectangle (S : ι → κ → Finset α) :=
  Fintype.piFinset (fun i => Fintype.piFinset (S i))

lemma mem_rectangle {S : ι → κ → Finset α} {x : ι → κ → α} :
    x ∈ rectangle S ↔ ∀ i j, x i j ∈ S i j := by
  simp only [rectangle,Fintype.mem_piFinset]

lemma reset_mem {S : ι → κ → Finset α} {x : ι → κ → α} {i : ι} {j : κ} {z : α}
    (hx : x ∈ rectangle S) (hz : z ∈ S i j) : reset x i j z ∈ rectangle S := by
  replace hx := mem_rectangle.mp hx
  apply mem_rectangle.mpr
  intro i' j'
  by_cases h : i' = i
  · subst i'
    by_cases h' : j' = j
    · subst j'; simpa [reset] using hz
    simpa [reset,h'] using hx i j'
  simpa [reset,h] using hx i' j'

lemma refresh_entry (S : ι → κ → Finset α) (hs : (rectangle S).Nonempty)
    (i : ι) (j : κ) (f : (ι → κ → α) → ℝ) :
    avg (rectangle S) (fun x => avg (S i j) (fun z => f (reset x i j z))) =
      avg (rectangle S) f := by
  obtain ⟨x,hx⟩ := hs
  have ht : (S i j).Nonempty := ⟨_,mem_rectangle.mp hx i j⟩
  apply redraw ht (fun u => (reset u.1 i j u.2,u.1 i j)) _ _ f
  · intro u hu
    obtain ⟨h₁,h₂⟩ := mem_product.mp hu
    exact mem_product.mpr ⟨reset_mem h₁ h₂,mem_rectangle.mp h₁ i j⟩
  · rintro ⟨x,z⟩
    simp [reset]

end avg
end FourTerm
