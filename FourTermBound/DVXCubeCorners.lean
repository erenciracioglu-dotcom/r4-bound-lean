module

public import FourTermBound.DVXCubeBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open Cubes Cubes.Count

variable {n : ℕ} {V : Progressions n}

/-- The 3-cube whose first face is the parallelogram `q.1` and whose corner
opposite to the first corner on the parallel face is `q.2`. -/
def oct (q : (Pt n × Pt n × Pt n) × Pt n) : Table n 3 :=
  fun i => fun o => match o with
    | none => q.1.1 i
    | some j => if j = 0 then q.1.2.1 i - q.1.1 i
        else if j = 1 then q.1.2.2 i - q.1.1 i else q.2 i - q.1.1 i

lemma corner_01 (X : Table n 3) :
    point (rows X) {0,1} = point (rows X) {0} + point (rows X) {1} - point (rows X) ∅ := by
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,face_eq,atFace,sum_empty,sum_singleton,
    sum_pair (by decide : (0 : Fin 3) ≠ 1),add_zero]
  ring

lemma corner_02 (X : Table n 3) :
    point (rows X) {0,2} = point (rows X) {2} + (point (rows X) {0} - point (rows X) ∅) := by
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,face_eq,atFace,sum_empty,sum_singleton,
    sum_pair (by decide : (0 : Fin 3) ≠ 2),add_zero]
  ring

lemma corner_12 (X : Table n 3) :
    point (rows X) {1,2} = point (rows X) {2} + (point (rows X) {1} - point (rows X) ∅) := by
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,face_eq,atFace,sum_empty,sum_singleton,
    sum_pair (by decide : (1 : Fin 3) ≠ 2),add_zero]
  ring

lemma corner_all (X : Table n 3) :
    point (rows X) univ = point (rows X) {2} +
      (point (rows X) {0} + point (rows X) {1} - point (rows X) ∅ - point (rows X) ∅) := by
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,face_eq,atFace,sum_empty,sum_singleton,
    Fin.sum_univ_three,add_zero]
  ring

lemma oct_e (q : (Pt n × Pt n × Pt n) × Pt n) : point (rows (oct q)) ∅ = q.1.1 := by
  funext i
  rw [face_eq]
  simp [oct,atFace]

lemma oct_0 (q : (Pt n × Pt n × Pt n) × Pt n) : point (rows (oct q)) {0} = q.1.2.1 := by
  funext i
  rw [face_eq]
  simp [oct,atFace]

lemma oct_1 (q : (Pt n × Pt n × Pt n) × Pt n) : point (rows (oct q)) {1} = q.1.2.2 := by
  funext i
  rw [face_eq]
  simp [oct,atFace]

lemma oct_2 (q : (Pt n × Pt n × Pt n) × Pt n) : point (rows (oct q)) {2} = q.2 := by
  funext i
  rw [face_eq]
  simp [oct,atFace]

lemma oct_01 (q : (Pt n × Pt n × Pt n) × Pt n) :
    point (rows (oct q)) {0,1} = q.1.2.1 + q.1.2.2 - q.1.1 := by
  rw [corner_01,oct_0,oct_1,oct_e]

lemma oct_02 (q : (Pt n × Pt n × Pt n) × Pt n) :
    point (rows (oct q)) {0,2} = q.2 + (q.1.2.1 - q.1.1) := by
  rw [corner_02,oct_2,oct_0,oct_e]

lemma oct_12 (q : (Pt n × Pt n × Pt n) × Pt n) :
    point (rows (oct q)) {1,2} = q.2 + (q.1.2.2 - q.1.1) := by
  rw [corner_12,oct_2,oct_1,oct_e]

lemma oct_all (q : (Pt n × Pt n × Pt n) × Pt n) :
    point (rows (oct q)) univ = q.2 + (q.1.2.1 + q.1.2.2 - q.1.1 - q.1.1) := by
  rw [corner_all,oct_2,oct_0,oct_1,oct_e]

lemma oct_inv (X : Table n 3) :
    oct ((point (rows X) ∅,point (rows X) {0},point (rows X) {1}),point (rows X) {2}) = X := by
  funext i o
  rcases o with _|j
  · simp [oct,face_eq,atFace]
  fin_cases j
  · simp [oct,face_eq,atFace]
  · simp [oct,face_eq,atFace]
  · simp [oct,face_eq,atFace]

lemma oct_inj : Function.Injective (oct (n:=n)) := by
  intro s t h
  have h0 : s.1.1 = t.1.1 := by rw [← oct_e s,← oct_e t,h]
  have h1 : s.1.2.1 = t.1.2.1 := by rw [← oct_0 s,← oct_0 t,h]
  have h2 : s.1.2.2 = t.1.2.2 := by rw [← oct_1 s,← oct_1 t,h]
  have h3 : s.2 = t.2 := by rw [← oct_2 s,← oct_2 t,h]
  exact Prod.ext (Prod.ext h0 (Prod.ext h1 h2)) h3

lemma cube_faces (s : Face 3) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0,1} ∨ s = {2} ∨ s = {0,2} ∨ s = {1,2} ∨ s = univ := by
  revert s
  decide

lemma prod_cube {α : Type} [CommMonoid α] (g : Face 3 → α) :
    ∏ s, g s = g ∅ * g {0} * g {1} * g {0,1} *
      (g {2} * (g {0,2} * g {1,2} * g univ)) := by
  have he : (univ : Finset (Face 3)) = {∅,{0},{1},{0,1},{2},{0,2},{1,2},univ} := by decide
  rw [he,prod_insert (by decide),prod_insert (by decide),prod_insert (by decide),
    prod_insert (by decide),prod_insert (by decide),prod_insert (by decide),
    prod_insert (by decide),prod_singleton]
  simp only [mul_assoc]

lemma oct_image (V : Progressions n) : cubes 3 V = (octs V.support).image oct := by
  ext X
  rw [mem_cubes,mem_image]
  constructor
  · intro h
    refine ⟨((point (rows X) ∅,point (rows X) {0},point (rows X) {1}),point (rows X) {2}),
      ?_,oct_inv X⟩
    refine mem_octs.mpr ⟨⟨mem_quads.mpr ⟨⟨h ∅,h {0},h {1}⟩,?_⟩,h {2}⟩,?_,?_,?_⟩
    · show point (rows X) {0} + point (rows X) {1} - point (rows X) ∅ ∈ V.support
      rw [← corner_01]
      exact h {0,1}
    · show point (rows X) {2} + (point (rows X) {0} - point (rows X) ∅) ∈ V.support
      rw [← corner_02]
      exact h {0,2}
    · show point (rows X) {2} + (point (rows X) {1} - point (rows X) ∅) ∈ V.support
      rw [← corner_12]
      exact h {1,2}
    · show point (rows X) {2} + (point (rows X) {0} + point (rows X) {1} -
        point (rows X) ∅ - point (rows X) ∅) ∈ V.support
      rw [← corner_all]
      exact h univ
  rintro ⟨q,hq,rfl⟩ s
  obtain ⟨⟨hquad,he⟩,c1,c2,c3⟩ := mem_octs.mp hq
  obtain ⟨⟨h0,h1,h2⟩,h3⟩ := mem_quads.mp hquad
  rcases cube_faces s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [oct_e]
    exact h0
  · rw [oct_0]
    exact h1
  · rw [oct_1]
    exact h2
  · rw [oct_01]
    exact h3
  · rw [oct_2]
    exact he
  · rw [oct_02]
    exact c1
  · rw [oct_12]
    exact c2
  · rw [oct_all]
    exact c3

/-- The sum over the 3-cubes of a product of progressions, as a sum over
corners. -/
theorem cube_sum (V : Progressions n) (g : Face 3 → Pt n → ℂ) :
    ∑ X ∈ cubes 3 V, ∏ s, g s (point (rows X) s) =
      ∑ q ∈ octs V.support,
        g ∅ q.1.1 * g {0} q.1.2.1 * g {1} q.1.2.2 * g {0,1} (q.1.2.1 + q.1.2.2 - q.1.1) *
          (g {2} q.2 * (g {0,2} (q.2 + (q.1.2.1 - q.1.1)) *
            g {1,2} (q.2 + (q.1.2.2 - q.1.1)) *
            g univ (q.2 + (q.1.2.1 + q.1.2.2 - q.1.1 - q.1.1)))) := by
  rw [oct_image,sum_image oct_inj.injOn]
  refine sum_congr rfl fun q _ => ?_
  rw [prod_cube,oct_e,oct_0,oct_1,oct_01,oct_2,oct_02,oct_12,oct_all]

theorem cube_card (V : Progressions n) : (cubes 3 V).card = (octs V.support).card := by
  rw [oct_image,card_image_of_injective _ oct_inj]

/-- The 3-cube average in corner form. -/
theorem cube_avg (V : Progressions n) (g : Face 3 → Pt n → ℂ) :
    cavg (cubes 3 V) (fun X => ∏ s, g s (point (rows X) s)) =
      cavg (octs V.support) (fun q =>
        g ∅ q.1.1 * g {0} q.1.2.1 * g {1} q.1.2.2 * g {0,1} (q.1.2.1 + q.1.2.2 - q.1.1) *
          (g {2} q.2 * (g {0,2} (q.2 + (q.1.2.1 - q.1.1)) *
            g {1,2} (q.2 + (q.1.2.2 - q.1.1)) *
            g univ (q.2 + (q.1.2.1 + q.1.2.2 - q.1.1 - q.1.1))))) := by
  rw [cavg,cavg,cube_sum,cube_card]

end DX
end FourTerm
