module

public import FourTermBound.DVZeroCubes
public import FourTermBound.DVCMean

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
variable {n a L : ℕ} {I : Box} {b : ℝ}

def dotTable (x : Pt n) : Table n 0 := fun i _ => x i

lemma dot_face (x : Pt n) (s : Face 0) : point (rows (dotTable x)) s = x := by
  have he : s = ∅ := Subsingleton.elim _ _
  funext i
  rw [he,face_eq]
  simp [atFace,dotTable]

lemma dot_inj : Function.Injective (dotTable (n:=n)) := by
  intro x y h
  exact funext fun i => congrFun (congrFun h i) none

lemma dot_image (V : Progressions n) :
    cubes 0 V = V.support.image dotTable := by
  ext X
  rw [mem_cubes,mem_image]
  constructor
  · intro h
    refine ⟨point (rows X) ∅,h ∅,?_⟩
    funext i t
    rw [dotTable,face_eq]
    rcases t with _|j
    · simp [atFace]
    · exact Fin.elim0 j
  rintro ⟨x,hx,rfl⟩ s
  rwa [dot_face]

lemma dot_average (V : Progressions n) (f : Table n 0 → ℂ) :
    cavg (cubes 0 V) f = cavg V.support (fun x => f (dotTable x)) := by
  rw [dot_image,cavg,sum_image dot_inj.injOn,card_image_of_injective _ dot_inj]
  rfl

lemma prod_zero_face {α : Type} [CommMonoid α] (g : Face 0 → α) : ∏ i, g i = g ∅ := by
  have he : (univ : Finset (Face 0)) = {∅} := by
    ext s
    rw [mem_singleton]
    exact iff_of_true (mem_univ _) (Subsingleton.elim _ _)
  rw [he,prod_singleton]

end Count
end Cubes
end FourTerm
