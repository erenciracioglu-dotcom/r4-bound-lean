module

public import FourTermBound.DVCubePoints
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
open DM DM.Cube
variable {α κ : Type} [Fintype α] {n j q : ℕ} {X : Data n j}

def Covers (H : AddSubgroup (α → ℤ)) (q : ℕ) := ∀ x : α → ℤ, q • x ∈ H

def reduction (α : Type) (q : ℕ) : (α → ℤ) →+ (α → ZMod q) where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

omit [Fintype α] in
lemma divides {x : α → ℤ} : x ∈ (reduction α q).ker ↔ ∃ y : α → ℤ, q • y = x := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    have h' (i : α) : (q:ℤ) ∣ x i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose y hy using h'
    refine ⟨y,?_⟩
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,← hy]
  rintro ⟨y,rfl⟩
  funext i
  simp [reduction,nsmul_eq_mul]

variable {H : AddSubgroup (α → ℤ)}

omit [Fintype α] in
lemma Covers.ker (h : Covers H q) : (reduction α q).ker ≤ H := by
  intro x hx
  obtain ⟨y,rfl⟩ := divides.mp hx
  exact h y

lemma Covers.index_dvd (h : Covers H q) : H.index ∣ q ^ Fintype.card α := by
  apply (AddSubgroup.index_dvd_of_le h.ker).trans
  rw [AddSubgroup.index_ker]
  have ht := (reduction α q).range.card_mul_index
  rw [Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card (α:=α)] at ht
  exact ⟨_,ht.symm⟩

lemma Covers.finite (h : Covers H q) (hq : 0 < q) : 0 < H.index :=
  Nat.pos_of_dvd_of_pos h.index_dvd (pow_pos hq _)

omit [Fintype α] in
lemma Covers.modular (h : Covers H q) {x y : α → ℤ} (he : ∀ i, (x i:ZMod q) = y i) :
    x ∈ H ↔ y ∈ H := by
  have hx : x-y ∈ H := h.ker (AddMonoidHom.mem_ker.mpr
    (by rw [map_sub,sub_eq_zero]; exact funext he))
  exact ⟨fun hw => by simpa using H.sub_mem hw hx,
    fun hw => by simpa using H.add_mem hx hw⟩

end Cubes
end FourTerm
