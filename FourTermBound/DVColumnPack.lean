module

public import FourTermBound.DVColumnBasis
public import FourTermBound.DVRefresh

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ}
abbrev Col (j : ℕ) := Var j → ℤ

def band (L : ℕ) := Icc (-(L:ℤ)) (L:ℤ)

lemma band_size (L : ℕ) : (band L).card = 2*L+1 := by
  rw [band,Int.card_Icc]
  omega

lemma band_pos (L : ℕ) : (band L).Nonempty := by
  rw [← card_pos,band_size]
  omega

lemma pack (s : Finset ℤ) (hs : s ⊆ band L)
    (h : ∀ a ∈ s, ∀ b ∈ s, a < b → (m:ℤ) ≤ b-a) :
    s.card * m ≤ 2*L + m := by
  let t := Ico (-(L:ℤ)) ((L:ℤ)+m)
  let f : ℤ × ℕ → ℤ := fun p => p.1 + p.2
  have he : (s ×ˢ range m).card ≤ t.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨a,b⟩ hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      have hx := mem_Icc.mp (hs ha)
      replace hb := mem_range.mp hb
      apply mem_Ico.mpr
      simp only [f]
      omega
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hp' hh
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hc,hd⟩ := mem_product.mp hp'
    replace hb := mem_range.mp hb
    replace hd := mem_range.mp hd
    simp only [f] at hh
    rcases lt_trichotomy a c with hx|rfl|hx
    · have := h a ha c hc hx
      omega
    · exact Prod.ext rfl (by simp; omega)
    have := h c hc a ha hx
    omega
  rw [card_product,card_range] at he
  unfold t at he
  rw [Int.card_Ico] at he
  omega

def tailVec (c : Col j) : Pt j := fun i => c (some i)

lemma axis_sub (x : Col j) (i : Fin j) (a b : ℤ) :
    tailVec (Function.update x (some i) b) - tailVec (Function.update x (some i) a) =
      axis i (b-a) := by
  funext t
  by_cases h : t=i
  · simp [h,tailVec,axis_eq]
  simp [tailVec,axis_eq,h,Ne.symm h]

lemma Spaced.line (h : Spaced H i m) (x : Col j) (L : ℕ) :
    ((band L).filter fun z => tailVec (Function.update x (some i) z) ∈ H).card * m ≤
      2*L + m := by
  apply pack _ (filter_subset _ _)
  intro a ha b hb hab
  apply h _ (sub_pos.mpr hab)
  rw [← axis_sub x]
  exact H.sub_mem (mem_filter.mp hb).2 (mem_filter.mp ha).2

end Count
end Cubes
end FourTerm
