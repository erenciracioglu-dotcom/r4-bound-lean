module

public import FourTermBound.DVLargeIndex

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
variable {L : ℕ} {b r : ℝ}


def joined (p : Table n j × Table m j) : Table (n+m) j := Fin.append p.1 p.2

lemma joined_inj : Function.Injective (joined (n:=n) (m:=m) (j:=j)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  apply Prod.ext
  · funext i
    simpa [joined] using congrFun h (Fin.castAdd m i)
  funext i
  simpa [joined] using congrFun h (Fin.natAdd n i)

def head (V : Progressions (n+m)) := block V ((Fin.castAdd m : Fin n → Fin (n+m)))
def tail (V : Progressions (n+m)) := block V ((Fin.natAdd n : Fin m → Fin (n+m)))

lemma append_mem (V : Progressions (n+m)) (x : Table n j) (y : Table m j) :
    Fin.append x y ∈ cubes j V ↔ x ∈ cubes j (head V) ∧ y ∈ cubes j (tail V) := by
  simp only [cubes,Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.append_left,head,block,Progressions.axis] using h (Fin.castAdd m i),
      fun i => by simpa only [Fin.append_right,tail,block,Progressions.axis] using h (Fin.natAdd n i)⟩
  rintro ⟨hx,hy⟩ i
  cases i using Fin.addCases with
  | left t => rw [Fin.append_left]; exact hx t
  | right t => rw [Fin.append_right]; exact hy t

lemma join_all (V : Progressions (n+m)) (j : ℕ) :
    cubes j V = (cubes j (head V) ×ˢ cubes j (tail V)).image joined := by
  ext X
  rw [mem_image]
  constructor
  · intro hx
    let x := X ∘ (Fin.castAdd m : Fin n → Fin (n+m))
    let y := X ∘ (Fin.natAdd n : Fin m → Fin (n+m))
    have he : Fin.append x y = X := by
      funext t
      cases t using Fin.addCases with
      | left t => rw [Fin.append_left]; rfl
      | right t => rw [Fin.append_right]; rfl
    exact ⟨(x,y),mem_product.mpr ((append_mem V x y).mp (by rwa [he])),he⟩
  rintro ⟨⟨x,y⟩,h,rfl⟩
  exact (append_mem V x y).mpr (mem_product.mp h)

lemma split (V : Progressions (n+m)) (g : Table (n+m) j → ℂ) :
    cavg (cubes j V) g =
      cavg (cubes j (head V)) (fun x => cavg (cubes j (tail V)) (fun y => g (Fin.append x y))) := by
  rw [join_all V j]
  simp only [cavg,sum_image joined_inj.injOn,card_image_of_injective _ joined_inj,
    card_product,Nat.cast_mul,Complex.ofReal_mul,sum_product,joined]
  simp only [div_eq_mul_inv,mul_inv_rev,← sum_mul]
  ring

end Count
end Cubes
end FourTerm
