module

public import FourTermBound.DVFiberShifts
public import FourTermBound.DVFiberBoxes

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

variable {D : β → ℝ} {r : ℝ} {s : Finset (β → ℤ)} {v : β → ℤ}

def allowedSet (A : Matrix α α ℤ) (B : Matrix α β ℤ) (z : α → ℤ) (D : β → ℝ) :=
  (box D 4).filter fun x => image A B x = proj A z

def plus (p : (β → ℤ) × (β → ℤ)) := p.1+p.2

def packed (A : Matrix α α ℤ) (B : Matrix α β ℤ) (z : α → ℤ)
    (D : β → ℝ) (s : Finset (β → ℤ)) := ((allowedSet A B z D) ×ˢ s).image plus

namespace Representatives
variable (h : Representatives A B s)
include h

lemma size (hv : v ∈ s) (i : β) : |(v i:ℝ)| ≤ A.det.natAbs := by
  simpa only [Int.cast_abs,Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr (h.small v hv i)

lemma unique (D : β → ℝ) (z : α → ℤ) :
    Set.InjOn (plus (β:=β)) ↑(allowedSet A B z D ×ˢ s) := by
  rintro ⟨x,u⟩ hx ⟨y,v⟩ hy he
  obtain ⟨hx,hu⟩ := mem_product.mp hx
  obtain ⟨hy,hv⟩ := mem_product.mp hy
  change x+u = y+v at he
  have ht := congrArg (image A B) he
  rw [map_add,map_add,(mem_filter.mp hx).2,(mem_filter.mp hy).2] at ht
  obtain rfl : u = v := h.inj hu hv (add_left_cancel ht)
  exact Prod.ext (add_right_cancel he) rfl

lemma contains (hz : z ∈ lattice A B) (hD : ∀ i, (A.det.natAbs:ℝ) ≤ D i) :
    box D 3 ⊆ packed A B z D s := by
  intro y hy
  have hs : image A B y - proj A z ∈ (image A B).range :=
    AddSubgroup.sub_mem _ (AddMonoidHom.mem_range.mpr ⟨y,rfl⟩) hz
  obtain ⟨u,hu,he⟩ := h.full _ hs
  have ht : y-u ∈ box D 4 := by
    simpa only [show (3:ℝ)+1 = 4 by norm_num] using sub_box hy (fun i => (h.size hu i).trans (hD i))
  refine mem_image.mpr ⟨(y-u,u),mem_product.mpr ⟨mem_filter.mpr ⟨ht,?_⟩,hu⟩,sub_add_cancel _ _⟩
  rw [map_sub,he,sub_sub_cancel]

lemma inside (z : α → ℤ) (hD : ∀ i, (A.det.natAbs:ℝ) ≤ D i) :
    packed A B z D s ⊆ box D 5 := by
  intro y hy
  obtain ⟨⟨x,u⟩,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hu⟩ := mem_product.mp hx
  change x+u ∈ _
  simpa only [show (4:ℝ)+1 = 5 by norm_num] using add_box (mem_filter.mp hx).1 (fun i => (h.size hu i).trans (hD i))

lemma count (z : α → ℤ) (hD : ∀ i, (A.det.natAbs:ℝ) ≤ D i) :
    (allowedSet A B z D).card * s.card ≤ (box D 5).card := by
  have hi := card_le_card (h.inside z hD)
  rwa [packed,card_image_of_injOn (h.unique _ _),card_product] at hi

end Representatives
end FiberSum
end FourTerm
