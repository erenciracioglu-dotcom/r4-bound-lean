module

public import FourTermBound.DVFiberShifts
public import FourTermBound.DVFiberCells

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

namespace Cover
open MeasureTheory
open scoped ENNReal
variable {s : Finset (β → ℤ)} {w : α → ℤ}

/-- A deck pair, together with a representative of the free columns
modulo the pivot, determines an output label and a free translate. -/
def label (A : Matrix α α ℤ) (B : Matrix α β ℤ) (w : α → ℤ) (x : β → ℤ) :
    ↥(lattice A B) :=
  ⟨A.mulVec w+B.mulVec x,mem_lattice.mpr ⟨x,w,rfl⟩⟩

def reindex (A : Matrix α α ℤ) (B : Matrix α β ℤ) (s : Finset (β → ℤ)) :
    ↥s × (α → ℤ) × (β → ℤ) → ↥(lattice A B) × (β → ℤ) :=
  fun p => (label A B p.2.1 p.2.2,p.2.2 + p.1.val)

lemma label_proj (w : α → ℤ) (x : β → ℤ) :
    proj A (label A B w x).val = image A B x :=
  (allowed.mpr ⟨w,rfl⟩).symm

lemma one_to_one (hA : A.det ≠ 0) (hs : Representatives A B s) :
    Function.Injective (reindex A B s) := by
  rintro ⟨r,v,k⟩ ⟨r',v',k'⟩ he
  change (label A B v k,k+r.val) = (label A B v' k',k'+r'.val) at he
  obtain ⟨hl,ht⟩ := Prod.mk.inj he
  have hi : image A B k = image A B k' := by rw [← label_proj v,hl,label_proj]
  have hf := congrArg (image A B) ht
  rw [map_add,map_add,hi] at hf
  obtain rfl : r=r' := Subtype.ext (hs.inj r.property r'.property (add_left_cancel hf))
  obtain rfl : k=k' := add_right_cancel ht
  have hm : A.mulVec v+B.mulVec k = A.mulVec v'+B.mulVec k := congrArg Subtype.val hl
  obtain rfl : v=v' := cancel hA (add_right_cancel hm)
  rfl

lemma onto (hs : Representatives A B s) : Function.Surjective (reindex A B s) := by
  rintro ⟨⟨z,hz⟩,k⟩
  have hm : image A B k - proj A z ∈ (image A B).range :=
    AddSubgroup.sub_mem _ (AddMonoidHom.mem_range.mpr ⟨k,rfl⟩) hz
  obtain ⟨r,hr,he⟩ := hs.full _ hm
  have hi : image A B (k-r) = proj A z := by rw [map_sub,he,sub_sub_cancel]
  obtain ⟨v,hv⟩ := allowed.mp hi
  exact ⟨(⟨r,hr⟩,v,k-r),Prod.ext (Subtype.ext hv) (sub_add_cancel _ _)⟩

theorem bijective (hA : A.det ≠ 0) (hs : Representatives A B s) :
    Function.Bijective (reindex A B s) := ⟨one_to_one hA hs,onto hs⟩

end Cover
end FiberSum
end FourTerm
