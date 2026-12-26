module

public import FourTermBound.DVFiberSplit

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix LinearMesh
namespace Split
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
  (e : α ↪ ι) (R : Matrix α ι ℤ) {d : ι → ℝ} {a Y δ : ℝ} {w : ι → ℤ → ℝ}

def event (d : ι → ℝ) (w : ι → ℤ → ℝ) (z : α → ℤ) :=
  ∑ u ∈ box d 3, (∏ i, w i (u i)) * if R.mulVec u=z then (1:ℝ) else 0

omit [DecidableEq α] in
lemma sum_split (d : ι → ℝ) (F : (ι → ℤ) → ℝ) :
    ∑ u ∈ box d 3, F u =
      ∑ x ∈ box (d ∘ incl e) 3, ∑ v ∈ box (d ∘ e) 3, F (join e x v) := by
  let G (v : (Free e → ℤ) × (α → ℤ)) := F (join e v.1 v.2)
  rw [← sum_product (f:=G)]
  apply sum_bij' (fun u _ => (u ∘ incl e,u ∘ e)) (fun p _ => join e p.1 p.2)
  · intro u hu
    exact mem_product.mpr ⟨box_mem.mpr (fun i => box_mem.mp hu (incl e i)),
      box_mem.mpr (fun i => box_mem.mp hu (e i))⟩
  · rintro ⟨x,v⟩ hp
    obtain ⟨hx,hv⟩ := mem_product.mp hp
    apply box_mem.mpr
    intro i
    obtain ⟨j,rfl⟩ := (order e).surjective i
    cases j with
    | inl j =>
      change |(join e x v (e j):ℝ)| ≤ 3*d (e j)
      rw [fst]
      exact box_mem.mp hv j
    | inr j =>
      change |(join e x v (incl e j):ℝ)| ≤ 3*d (incl e j)
      rw [snd]
      exact box_mem.mp hx j
  · intro u _
    exact split _ _
  · rintro ⟨x,v⟩ _
    simp only [Function.comp_def,fst,snd]
  intro u _
  simp only [G,split]

omit [DecidableEq α] in
lemma to_raw (hw : ∀ i, Sample (d i) a (w i)) (z : α → ℤ) :
    event R d w z =
      raw (left e R) (right e R) (d ∘ e) (d ∘ incl e)
        (family (d ∘ e) (w ∘ e)) (family (d ∘ incl e) (w ∘ incl e)) z := by
  rw [event,sum_split e,raw]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  have h₁ : ∀ i, Sample ((d ∘ e) i) a ((w ∘ e) i) := fun i => hw _
  have h₂ : ∀ i, Sample ((d ∘ incl e) i) a ((w ∘ incl e) i) := fun i => hw _
  rw [at_nodes h₁,at_nodes h₂,prod e,mul e]
  simp only [Function.comp_def,fst,snd]
  split_ifs <;> ring

def solution (d : ι → ℝ) (w : ι → ℤ → ℝ)
    (M : Matrix α α ℝ) (N : Matrix α (Free e) ℝ) :=
  output M N (family (d ∘ e) (w ∘ e)) (family (d ∘ incl e) (w ∘ incl e))

def core (d : ι → ℝ) (Y : ℝ) := rescale (left e R) (d ∘ e) Y
def flank (d : ι → ℝ) (Y : ℝ) := rescale (right e R) (d ∘ incl e) Y

end Split
end FiberSum
end FourTerm
