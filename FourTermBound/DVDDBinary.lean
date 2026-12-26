module

public import FourTermBound.DVBox
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DD.Binary
variable {n k l : ℕ} {F : Pt n → ℝ → Prop} {D r : ℝ}
  {S : Finset (Pt n)} {Y : Fin k → Pt n} {ω : Fin k → ℝ}

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def bits (x : Pt n) : Bits n := fun i => x i

def space (Y : Fin k → Pt n) := Submodule.span (ZMod 2) (Set.range (bits ∘ Y))

structure Free (F : Pt n → ℝ → Prop) (Y : Fin k → Pt n) (ω : Fin k → ℝ) : Prop where
  independent : LinearIndependent (ZMod 2) (bits ∘ Y)
  pos : ∀ i, 0 < ω i
  small : ∀ i, F (Y i) (ω i)

def Covers (F : Pt n → ℝ → Prop) (D : ℝ) (Y : Fin k → Pt n) :=
  ∀ x, F x D → bits x ∈ space Y

lemma bits_sub (x y : Pt n) : bits (x-y) = bits x - bits y := by
  ext i
  simp [bits]

lemma Free.size (h : Free F Y ω) : k ≤ n := by
  simpa only [Fintype.card_fin,Module.finrank_pi,Bits] using
    h.independent.fintype_card_le_finrank

lemma Free.complete (h : Free F Y ω) (hc : Covers F D Y)
    (hf : ∀ z : Bits n, ∃ x, F x D ∧ bits x = z) : k = n := by
  have ht : space Y = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x,hx,rfl⟩ := hf z
    exact hc x hx
  have he := linearIndependent_iff_card_eq_finrank_span.mp h.independent
  change Fintype.card (Fin k) = Module.finrank (ZMod 2) (space Y) at he
  rw [ht] at he
  simpa only [finrank_top,Module.finrank_pi,Fintype.card_fin,Bits] using he

lemma Free.cons (h : Free F Y ω) (hd : 0 < D)
    (x : Pt n) (hx : F x D) (ho : bits x ∉ space Y) :
    Free F (Fin.cons x Y) (Fin.cons D ω) := by
  constructor
  · have he : bits ∘ Fin.cons x Y = (Fin.cons (bits x) (bits ∘ Y) : Fin (k+1) → Bits n) := by
      ext i
      cases i using Fin.cases <;> simp
    rw [he]
    exact h.independent.finCons ho
  · intro i
    cases i using Fin.cases
    · exact hd
    simpa using h.pos _
  intro i
  cases i using Fin.cases
  · exact hx
  simpa using h.small _

end DD.Binary
end FourTerm
