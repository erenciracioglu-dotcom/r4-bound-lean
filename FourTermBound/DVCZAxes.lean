module

public import FourTermBound.DVCZProduct

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize ShiftRoth.Pair.Optimize.Levels
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C U P : Finset G}

variable {n m : ℕ} {δ : ℝ}

variable {x y : Fin m → G}

variable {Ξ : Finset (CharG (Fin m → G))} {K : ℝ}

def atIndex (i : Fin m) : (Fin m → G) →+ G := AddMonoidHom.mk' (fun x => x i) fun _ _ => rfl

def atAxis (i : Fin m) : G →+ (Fin m → G) :=
  AddMonoidHom.mk' (fun x j => if j=i then x else 0) (by
    intro x y
    ext j
    by_cases h : j=i <;> simp [h])

def together (Γ : Finset (CharG G)) (m : ℕ) : Finset (CharG (Fin m → G)) :=
  (univ ×ˢ Γ).image (fun p : Fin m × CharG G => p.2.compAddMonoidHom (atIndex p.1))

def parts (Ξ : Finset (CharG (Fin m → G))) : Finset (CharG G) :=
  (univ ×ˢ Ξ).image (fun p : Fin m × CharG (Fin m → G) => p.2.compAddMonoidHom (atAxis p.1))

omit [Fintype G] in
lemma together_card (Γ : Finset (CharG G)) (m : ℕ) :
    size (together Γ m) ≤ m*size Γ := by
  rw [together,size,size]
  exact (Nat.cast_le.mpr card_image_le).trans_eq (by simp)

omit [Fintype G] in
lemma parts_card (Ξ : Finset (CharG (Fin m → G))) :
    size (parts Ξ) ≤ m*size Ξ := by
  rw [parts,size,size]
  exact (Nat.cast_le.mpr card_image_le).trans_eq (by simp)

lemma together_ball (Γ : Finset (CharG G)) (m : ℕ) (r : ℝ) :
    ball (together Γ m) r = copies (ball Γ r) m := by
  ext x
  rw [mem_ball,copies_mem]
  constructor
  · intro hx i
    exact mem_ball.mpr fun χ hχ => hx _ (mem_image.mpr
      ⟨(i,χ),mem_product.mpr ⟨mem_univ _,hχ⟩,rfl⟩)
  intro hx χ hχ
  obtain ⟨⟨i,ψ⟩,hi,rfl⟩ := mem_image.mp hχ
  exact mem_ball.mp (hx i) ψ (mem_product.mp hi).2

omit [Fintype G] in
lemma along (x : Fin m → G) : ∑ i, atAxis i (x i) = x := by
  ext i
  simp [atAxis]

end CZ
end FourTerm
