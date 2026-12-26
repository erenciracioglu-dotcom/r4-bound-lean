module

public import FourTermBound.DVDNRestrict

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace Groups
def joined (p : Pt n × Pt m) : Pt (n+m) := Fin.append p.1 p.2

lemma joined_inj : Function.Injective (joined (n:=n) (m:=m)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  apply Prod.ext
  · funext i
    simpa [joined] using congrFun h (Fin.castAdd m i)
  funext i
  simpa [joined] using congrFun h (Fin.natAdd n i)

def head (V : Progressions (n+m)) := restrict V ((Fin.castAdd m : Fin n → Fin (n+m)))
def tail (V : Progressions (n+m)) := restrict V ((Fin.natAdd n : Fin m → Fin (n+m)))

lemma append_mem (V : Progressions (n+m)) (x : Pt n) (y : Pt m) :
    Fin.append x y ∈ V.support ↔ x ∈ (head V).support ∧ y ∈ (tail V).support := by
  simp only [Progressions.mem_support]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.append_left,head,restrict,Progressions.axis] using h (Fin.castAdd m i),
      fun i => by simpa only [Fin.append_right,tail,restrict,Progressions.axis] using h (Fin.natAdd n i)⟩
  rintro ⟨hx,hy⟩ i
  cases i using Fin.addCases with
  | left t => rw [Fin.append_left]; exact hx t
  | right t => rw [Fin.append_right]; exact hy t

lemma join_all (V : Progressions (n+m)) :
    V.support = ((head V).support ×ˢ (tail V).support).image joined := by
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

lemma split (V : Progressions (n+m)) (g : Pt (n+m) → ℝ) :
    avg (V.support) g =
      avg ((head V).support) (fun x => avg ((tail V).support) (fun y => g (Fin.append x y))) := by
  rw [join_all V]
  simp only [avg,sum_image joined_inj.injOn,card_image_of_injective _ joined_inj,
    card_product,Nat.cast_mul,sum_product,joined]
  simp only [div_eq_mul_inv,mul_inv_rev,← sum_mul]
  ring

end Groups
end DN
end FourTerm
