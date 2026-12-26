module

public import FourTermBound.DVDATrim
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DG.Walk
variable {G : Type} [AddCommGroup G] {A B U S : Finset G}
  {x y z : G} {a b r s t ε : ℝ}

open scoped Pointwise

abbrev Triples (G : Type) := Σ _ : G, G × G
abbrev Codes (G : Type) := (G × G) × (G × G)

def walks (A B U : Finset G) (r : ℝ) (x z : G) : Finset (Triples G) :=
  (middle A B U r x z).sigma fun y => common A B x y ×ˢ common A B z y

lemma many (hx : x ∈ keep A B U r) (hz : z ∈ keep A B U r) (hr : 0 ≤ r) :
    (U.card:ℝ)/2*r^2 ≤ (walks A B U r x z).card := by
  apply (mul_le_mul_of_nonneg_right (middle_large hx hz) (sq_nonneg r)).trans
  rw [walks,card_sigma,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  obtain ⟨h1,h2⟩ := middle_good hy
  rw [card_product,Nat.cast_mul,sq]
  exact mul_le_mul h1 h2 hr (Nat.cast_nonneg _)

def code (x z : G) (u : Triples G) : Codes G :=
  ((x-u.2.1,u.1-u.2.1),(u.1-u.2.2,z-u.2.2))

def evaluate (u : Codes G) := u.1.1-u.1.2+(u.2.1-u.2.2)
def list (B : Finset G) := (B ×ˢ B) ×ˢ (B ×ˢ B)
def paths (B : Finset G) (w : G) := (list B).filter fun u => evaluate u = w

lemma code_inj (x z : G) : Function.Injective (code x z) := by
  rintro ⟨y,a,b⟩ ⟨y',a',b'⟩ he
  simp only [code,Prod.mk.injEq,sub_right_inj] at he
  obtain ⟨⟨rfl,h⟩,_,rfl⟩ := he
  rw [sub_left_inj.mp h]

lemma encode (A B U : Finset G) (r : ℝ) (x z : G) :
    (walks A B U r x z).card ≤ (paths B (x-z)).card := by
  apply card_le_card_of_injOn (code x z) _ (code_inj x z).injOn
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_sigma.mp hp).2
  obtain ⟨_,h₁,h₃⟩ := in_common.mp h₁
  obtain ⟨_,h₂,h₄⟩ := in_common.mp h₂
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨h₁,h₃⟩,mem_product.mpr ⟨h₄,h₂⟩⟩,
    by unfold evaluate code; dsimp; abel⟩

lemma total (B S : Finset G) : ∑ w ∈ S, ((paths B w).card:ℝ) ≤ (B.card:ℝ)^4 := by
  simp only [paths,← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter (list B) S evaluate]
  apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
  rw [list,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

end DG.Walk
end FourTerm
