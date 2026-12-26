module

public import FourTermBound.DVCubeColumns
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

variable {V : Progressions n}
open scoped ComplexConjugate

def edge (xy : Pt n × Pt n) : Table n 1 :=
  fun i => fun t => match t with
    | none => xy.1 i
    | some _ => xy.2 i - xy.1 i

lemma edge_left (xy : Pt n × Pt n) : point (rows (edge xy)) ∅ = xy.1 := by
  funext i
  rw [face_eq]
  simp [edge,atFace]

lemma edge_right (xy : Pt n × Pt n) : point (rows (edge xy)) {0} = xy.2 := by
  funext i
  rw [face_eq]
  simp [edge,atFace]

lemma edge_inv (X : Table n 1) :
    edge (point (rows X) ∅,point (rows X) {0}) = X := by
  funext i s
  rcases s with _|j
  · simp [edge,face_eq,atFace]
  rw [Subsingleton.elim j 0]
  simp [edge,face_eq,atFace]

lemma edge_inj : Function.Injective (edge (n:=n)) := by
  intro x y h
  exact Prod.ext (by rw [← edge_left x,← edge_left y,h]) (by rw [← edge_right x,← edge_right y,h])

lemma edge_faces (s : Face 1) : s = ∅ ∨ s = {0} := by
  by_cases h : 0 ∈ s
  · right
    ext i
    rw [Subsingleton.elim i 0]
    exact iff_of_true h (mem_singleton_self _)
  left
  exact eq_empty_of_forall_notMem fun i => by rwa [Subsingleton.elim i 0]

lemma edge_image (V : Progressions n) :
    cubes 1 V = (V.support ×ˢ V.support).image edge := by
  ext X
  rw [mem_cubes,mem_image]
  constructor
  · intro h
    exact ⟨_,mem_product.mpr ⟨h ∅,h {0}⟩,edge_inv X⟩
  rintro ⟨x,hx,rfl⟩ s
  rcases edge_faces s with rfl|rfl
  · rw [edge_left]
    exact (mem_product.mp hx).1
  rw [edge_right]
  exact (mem_product.mp hx).2

lemma prod_edge {α : Type} [CommMonoid α] (g : Face 1 → α) :
    ∏ i, g i = g ∅ * g {0} := by
  have he : (univ : Finset (Face 1)) = {∅,{0}} := by
    ext s
    rw [mem_insert,mem_singleton]
    exact iff_of_true (mem_univ _) (edge_faces _)
  rw [he,prod_insert (by simp),prod_singleton]

end Count
end Cubes
end FourTerm
