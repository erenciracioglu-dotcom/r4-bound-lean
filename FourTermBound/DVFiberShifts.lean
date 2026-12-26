module

public import FourTermBound.DVFiberIndex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

lemma periodic (hA : A.det ≠ 0) (B : Matrix α β ℤ) (v : β → ℤ) :
    image A B (A.det.natAbs • v) = 0 := by
  change proj A (B.mulVecLin _) = 0
  rw [map_nsmul,← pivot_index hA]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ((pivot A).nsmul_index_mem _)

lemma reduce (hA : A.det ≠ 0) (B : Matrix α β ℤ) (u : (image A B).range) :
    ∃ r : β → ℤ, image A B r = u.val ∧ ∀ i, |r i| ≤ A.det.natAbs := by
  obtain ⟨v,hv⟩ := AddMonoidHom.mem_range.mp u.property
  let J := (A.det.natAbs:ℤ)
  have hJ : 0 < J := by unfold J; exact_mod_cast Int.natAbs_pos.mpr hA
  let r := fun i => v i % J
  let w := fun i => v i / J
  have he : r + A.det.natAbs • w = v := by
    funext i
    rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
    exact Int.emod_add_mul_ediv _ _
  refine ⟨r,?_,fun i => ?_⟩
  · rw [← he,map_add,periodic hA,add_zero] at hv
    exact hv
  rw [abs_of_nonneg (Int.emod_nonneg _ hJ.ne')]
  exact (Int.emod_lt_of_pos _ hJ).le

structure Representatives (A : Matrix α α ℤ) (B : Matrix α β ℤ) (s : Finset (β → ℤ)) : Prop where
  cost : s.card * (lattice A B).index = A.det.natAbs
  small : ∀ r ∈ s, ∀ i, |r i| ≤ A.det.natAbs
  inj : Set.InjOn (image A B) ↑s
  full : ∀ t ∈ (image A B).range, ∃ r ∈ s, image A B r = t

theorem shifts (hA : A.det ≠ 0) (B : Matrix α β ℤ) :
    ∃ s, Representatives A B s := by
  have hp := fraction hA B
  have hh := Int.natAbs_pos.mpr hA
  rw [← hp] at hh
  have hf := (Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_right hh)).2
  let _ : Fintype (image A B).range := Fintype.ofFinite _
  choose r he hu using reduce hA B
  have hi : Function.Injective r := by
    intro x y h
    exact Subtype.ext ((he x).symm.trans ((congrArg _ h).trans (he y)))
  refine ⟨univ.image r,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,← Nat.card_eq_fintype_card]
    exact hp
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact hu a
  · intro x hx y hy h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    rw [he,he] at h
    exact congrArg r (Subtype.ext h)
  intro t ht
  exact ⟨r ⟨t,ht⟩,mem_image_of_mem _ (mem_univ _),he _⟩

end FiberSum
end FourTerm
