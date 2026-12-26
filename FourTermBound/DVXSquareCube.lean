module

public import FourTermBound.DVEdgeCube

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000

namespace DX
open Cubes Cubes.Count

variable {n : ℕ} {V : Progressions n}

/-- The 2-cube with corners `x`, `y`, `z` and `y + z - x`. -/
def quad (t : Pt n × Pt n × Pt n) : Table n 2 :=
  fun i => fun o => match o with
    | none => t.1 i
    | some j => if j = 0 then t.2.1 i - t.1 i else t.2.2 i - t.1 i

lemma quad_00 (t : Pt n × Pt n × Pt n) : point (rows (quad t)) ∅ = t.1 := by
  funext i
  rw [face_eq]
  simp [quad,atFace]

lemma quad_10 (t : Pt n × Pt n × Pt n) : point (rows (quad t)) {0} = t.2.1 := by
  funext i
  rw [face_eq]
  simp [quad,atFace]

lemma quad_01 (t : Pt n × Pt n × Pt n) : point (rows (quad t)) {1} = t.2.2 := by
  funext i
  rw [face_eq]
  simp [quad,atFace]

/-- The fourth corner of a 2-cube. -/
lemma table_fourth (X : Table n 2) :
    point (rows X) univ = point (rows X) {0} + point (rows X) {1} - point (rows X) ∅ := by
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,face_eq,atFace,sum_empty,sum_singleton,
    Fin.sum_univ_two,add_zero]
  ring

lemma quad_11 (t : Pt n × Pt n × Pt n) :
    point (rows (quad t)) univ = t.2.1 + t.2.2 - t.1 := by
  rw [table_fourth,quad_00,quad_10,quad_01]

lemma quad_inv (X : Table n 2) :
    quad (point (rows X) ∅,point (rows X) {0},point (rows X) {1}) = X := by
  funext i o
  rcases o with _|j
  · simp [quad,face_eq,atFace]
  fin_cases j
  · simp [quad,face_eq,atFace]
  · simp [quad,face_eq,atFace]

lemma quad_inj : Function.Injective (quad (n:=n)) := by
  intro s t h
  have h0 : s.1 = t.1 := by rw [← quad_00 s,← quad_00 t,h]
  have h1 : s.2.1 = t.2.1 := by rw [← quad_10 s,← quad_10 t,h]
  have h2 : s.2.2 = t.2.2 := by rw [← quad_01 s,← quad_01 t,h]
  exact Prod.ext h0 (Prod.ext h1 h2)

lemma square_faces (s : Face 2) : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = univ := by
  revert s
  decide

lemma prod_square {α : Type} [CommMonoid α] (g : Face 2 → α) :
    ∏ s, g s = g ∅ * g {0} * g {1} * g univ := by
  have he : (univ : Finset (Face 2)) = {∅,{0},{1},univ} := by decide
  rw [he,prod_insert (by decide),prod_insert (by decide),prod_insert (by decide),
    prod_singleton]
  simp only [mul_assoc]

/-- Triples of points of `S` whose fourth corner is in `S` too. -/
def quads (S : Finset (Pt n)) : Finset (Pt n × Pt n × Pt n) :=
  (S ×ˢ S ×ˢ S).filter fun t => t.2.1 + t.2.2 - t.1 ∈ S

lemma mem_quads {S : Finset (Pt n)} {t : Pt n × Pt n × Pt n} :
    t ∈ quads S ↔ (t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S) ∧ t.2.1 + t.2.2 - t.1 ∈ S := by
  rw [quads,mem_filter,mem_product,mem_product]

lemma quad_image (V : Progressions n) : cubes 2 V = (quads V.support).image quad := by
  ext X
  rw [mem_cubes,mem_image]
  constructor
  · intro h
    refine ⟨(point (rows X) ∅,point (rows X) {0},point (rows X) {1}),?_,quad_inv X⟩
    refine mem_quads.mpr ⟨⟨h ∅,h {0},h {1}⟩,?_⟩
    show point (rows X) {0} + point (rows X) {1} - point (rows X) ∅ ∈ V.support
    rw [← table_fourth]
    exact h univ
  rintro ⟨t,ht,rfl⟩ s
  obtain ⟨⟨h0,h1,h2⟩,h3⟩ := mem_quads.mp ht
  rcases square_faces s with rfl|rfl|rfl|rfl
  · rw [quad_00]
    exact h0
  · rw [quad_10]
    exact h1
  · rw [quad_01]
    exact h2
  · rw [quad_11]
    exact h3

/-- The sum over the 2-cubes of a product of progressions, as a sum over
three corners. -/
theorem square_sum (V : Progressions n) (g : Face 2 → Pt n → ℂ) :
    ∑ X ∈ cubes 2 V, ∏ s, g s (point (rows X) s) =
      ∑ t ∈ quads V.support,
        g ∅ t.1 * g {0} t.2.1 * g {1} t.2.2 * g univ (t.2.1 + t.2.2 - t.1) := by
  rw [quad_image,sum_image quad_inj.injOn]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_square,quad_00,quad_10,quad_01,quad_11]

theorem square_card (V : Progressions n) : (cubes 2 V).card = (quads V.support).card := by
  rw [quad_image,card_image_of_injective _ quad_inj]

/-- The 2-cube average in three corners. -/
theorem square_avg (V : Progressions n) (g : Face 2 → Pt n → ℂ) :
    cavg (cubes 2 V) (fun X => ∏ s, g s (point (rows X) s)) =
      cavg (quads V.support) (fun t =>
        g ∅ t.1 * g {0} t.2.1 * g {1} t.2.2 * g univ (t.2.1 + t.2.2 - t.1)) := by
  rw [cavg,cavg,square_sum,square_card]

end DX
end FourTerm
