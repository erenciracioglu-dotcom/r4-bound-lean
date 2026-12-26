module

public import FourTermBound.DVProductSums

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {β : Type} (G : Blocks n m l)

abbrev Grouped (m l : ℕ) (β : Type) := Fin m → β × (Fin l → β × β)

def pack (t : Fin n → β) : Grouped m l β :=
  fun i => (t (G.r i),fun k => (t (G.x i k),t (G.y i k)))

lemma visits (t : Fin n) :
    (∃ i, G.r i = t) ∨ (∃ i k, G.x i k = t) ∨ (∃ i k, G.y i k = t) := by
  obtain ⟨⟨i,b⟩,rfl⟩ := G.index.surjective t
  by_cases h : b = 0
  · exact Or.inl ⟨i,by rw [h]; rfl⟩
  right
  have hp : 0 < b.val := Nat.pos_of_ne_zero fun h' => h (Fin.ext h')
  let k : Fin l := ⟨(b.val-1)/2,by omega⟩
  by_cases h' : 2*k.val+1 = b.val
  · exact Or.inl ⟨i,k,congrArg G.index (Prod.ext rfl (Fin.ext h'))⟩
  have ht : 2*k.val+2 = b.val := by unfold k at *; simp only at *; omega
  exact Or.inr ⟨i,k,congrArg G.index (Prod.ext rfl (Fin.ext ht))⟩

lemma pack_injective : Function.Injective (pack (β:=β) G) := by
  intro x y h
  funext t
  rcases visits G t with ⟨i,rfl⟩|⟨i,k,rfl⟩|⟨i,k,rfl⟩
  · exact congrArg (fun z => (z i).1) h
  · exact congrArg (fun z => ((z i).2 k).1) h
  exact congrArg (fun z => ((z i).2 k).2) h

def slot (z : β × (Fin l → β × β)) (b : Fin (2*l+1)) : β :=
  if h : b = 0 then z.1 else
    let k : Fin l := ⟨(b.val-1)/2,by omega⟩
    if 2*k.val+1 = b.val then (z.2 k).1 else (z.2 k).2

def flatten (z : Grouped m l β) (t : Fin n) : β :=
  slot (z (G.index.symm t).1) (G.index.symm t).2

lemma pack_flatten (z : Grouped m l β) : pack G (flatten G z) = z := by
  funext i
  apply Prod.ext
  · simp [pack,flatten,Blocks.r,slot]
  funext k
  have h₁ : (⟨2*k.val+1,by omega⟩:Fin (2*l+1)) ≠ 0 := by simp [Fin.ext_iff]
  have h₂ : (⟨2*k.val+2,by omega⟩:Fin (2*l+1)) ≠ 0 := by simp [Fin.ext_iff]
  have h₃ : (⟨(2*k.val+1-1)/2,by omega⟩:Fin l) = k := Fin.ext (by simp only; omega)
  have h₄ : (⟨(2*k.val+2-1)/2,by omega⟩:Fin l) = k := Fin.ext (by simp only; omega)
  simp only [pack,flatten,Blocks.x,Blocks.y,Equiv.symm_apply_apply,slot,dite_eq_right h₁,dite_eq_right h₂,
    h₃,h₄]
  split_ifs <;> first | rfl | omega

end Series
end Cubes
end FourTerm
