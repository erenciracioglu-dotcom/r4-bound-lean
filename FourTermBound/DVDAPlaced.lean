module

public import FourTermBound.DVDATiny

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped Pointwise
namespace DG.Model
open Derivatives
variable {I : Box} {t b : ℝ} {k d m n : ℕ} {f : Padded I → ℂ}
  {A U : Finset (Padded I × Padded I)}

variable {S T : Finset (PairInt I.n)} {p q : PairInt I.n}

/-- Match the abstract pairing's equality instance on the cyclic product. -/
abbrev classicalPad (I : Box) : DecidableEq (Padded I) :=
  fun a b => Classical.propDecidable (a=b)

attribute [local instance 2100] classicalPad

def Placed (I : Box) (S : Finset (PairInt I.n)) (A : Finset (Padded I × Padded I)) :=
  ∀ p ∈ S, reduction I p ∈ A

lemma placed (h : U ⊆ A) : Placed I (U.image (rep I)) A := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  rw [rep_id]
  exact h hx

lemma Placed.sum (h : Placed I S A) (hp : p ∈ S+S) :
    reduction I p ∈ A+A := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hp
  exact Finset.mem_add.mpr ⟨_,h x hx,_,h y hy,(map_add (reduction I) x y).symm⟩

lemma Placed.diff (h : Placed I S A) (hp : p ∈ 2 • S - 2 • S) :
    reduction I p ∈ 2 • A - 2 • A := by
  rw [two_nsmul] at hp ⊢
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp hp
  exact Finset.mem_sub.mpr ⟨_,h.sum hx,_,h.sum hy,(map_sub (reduction I) x y).symm⟩

lemma Placed.count (h : Placed I S A) (hl : Local I S) :
    (S+S).card ≤ (A+A).card :=
  card_le_card_of_injOn (reduction I) (fun _ hp => h.sum hp) hl.inject_sum

lemma Placed.unique (h : Placed I S A) (hl : Local I S) (hv : vertical A = ∅)
    (hp : p ∈ 2 • S - 2 • S) (hq : q ∈ 2 • S - 2 • S)
    (he : pad I p.1 = pad I q.1) : p = q :=
  by
    apply hl.inject_diff hp hq
    apply proper hv
    · exact h.diff hp
    · exact h.diff hq
    exact he

end DG.Model
end FourTerm
