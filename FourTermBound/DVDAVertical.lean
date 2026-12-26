module

public import FourTermBound.DVDAGrowth

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

open scoped Pointwise

lemma projected (hf : ∀ x, ‖f x‖ ≤ 1) (h : A ⊆ level C f r) :
    r*A.card ≤ (A.image Prod.fst).card := by
  have hs : A ⊆ A.image Prod.fst ×ˢ (univ : Finset G) :=
    fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
  apply (total_lower h).trans
  apply (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => pos C f x)).trans
  rw [sum_product]
  exact (sum_le_sum (s:=A.image Prod.fst) fun x _ => column C hf x).trans_eq (by simp)

def vertical (A : Finset (G × G)) :=
  (4 • A - 4 • A).filter fun z => z.1 = 0 ∧ z.2 ≠ 0

omit [Fintype G] in
lemma added (A : Finset (G × G)) (hx : x ∈ A) (hz : z ∈ vertical A) :
    x+z ∈ 5 • A - 4 • A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp (mem_filter.mp hz).1
  refine Finset.mem_sub.mpr ⟨x+a,?_,b,hb,add_sub_assoc _ _ _⟩
  rw [show 5 = (4:ℕ)+1 from rfl,succ_nsmul]
  exact Finset.mem_add.mpr ⟨a,ha,x,hx,add_comm _ _⟩

omit [Fintype G] in
lemma count_vertical (A : Finset (G × G)) :
    (A.image Prod.fst).card*(vertical A).card ≤ (5 • A - 4 • A).card := by
  have hh (u : G) : ∃ p : G × G, u ∈ A.image Prod.fst → p ∈ A ∧ p.1 = u := by
    by_cases h : u ∈ A.image Prod.fst
    · obtain ⟨p,hp,he⟩ := mem_image.mp h
      exact ⟨p,fun _ => ⟨hp,he⟩⟩
    exact ⟨0,fun hu => (h hu).elim⟩
  choose p hp using hh
  rw [← card_product]
  apply card_le_card_of_injOn (fun y => p y.1+y.2)
  · intro y hy
    obtain ⟨h1,h2⟩ := mem_product.mp hy
    exact added A (hp _ h1).1 h2
  rintro ⟨u,x⟩ h1 ⟨v,y⟩ h2 he
  obtain ⟨hu,hx⟩ := mem_product.mp h1
  obtain ⟨hv,hy⟩ := mem_product.mp h2
  change p u + x = p v + y at he
  have ht := congrArg Prod.fst he
  rw [Prod.fst_add,Prod.fst_add,(hp u hu).2,(hp v hv).2,(mem_filter.mp hx).2.1,
    (mem_filter.mp hy).2.1,add_zero,add_zero] at ht
  subst v
  rw [add_left_cancel he]

lemma Network.vertical_size (h : Network C f r A) (hf : ∀ x, ‖f x‖ ≤ 1) :
    r*(vertical A).card ≤ ((r^18)⁻¹)^(5+4) := by
  have ht := projected hf h.active
  have he : ((A.image Prod.fst).card:ℝ)*(vertical A).card ≤ (5 • A - 4 • A).card :=
    by exact_mod_cast count_vertical A
  apply le_of_mul_le_mul_right _ (by exact_mod_cast card_pos.mpr h.nonempty : 0 < (A.card:ℝ))
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans (he.trans (h.mixed 5 4))

end DG.Derivatives
end FourTerm
