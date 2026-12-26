module

public import FourTermBound.DVCubeTranslate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
open DM
variable {n j : ℕ}


abbrev Data (n j : ℕ) := Option (Fin j) → Pt n
abbrev Face (j : ℕ) := Finset (Fin j)

def point (X : Data n j) (s : Face j) : Pt n := Cube.vertex X s

def In (X : Data n j) (S : Finset (Pt n)) := ∀ s, point X s ∈ S

def Full (X : Data n j) :=
  LinearIndependent ℝ (fun i : Fin j => fun t => (X (some i) t:ℝ))

def hom (X : Data n j) (i : Option (Fin j)) : Option (Fin n) → ℤ
  | none => if i = none then 1 else 0
  | some t => X i t

lemma hom_full {X : Data n j} (h : Full X) :
    LinearIndependent ℝ (fun i : Fin j => fun t => (hom X (some i) t:ℝ)) := by
  let L : (Option (Fin n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f t => f (some t)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact LinearIndependent.of_comp L h

lemma hom_none (X : Data n j) (s : Face j) : Cube.vertex (hom X) s none = 1 := by
  simp [Cube.vertex,hom,Finset.sum_apply]

lemma hom_some (X : Data n j) (s : Face j) (t : Fin n) :
    Cube.vertex (hom X) s (some t) = point X s t := by
  simp only [point,Cube.vertex,Pi.add_apply,Finset.sum_apply,hom]

lemma hom_valid {b : ℝ} {X : Data n j} (h : Full X)
    (hj : (j:ℝ) ≤ b)
    (hx : ∀ s t, |(Cube.vertex (hom X) s t:ℝ)| ≤ exp b / 2) :
    Cube.Valid none (hom X) b := by
  refine ⟨by simp [hom],fun i => by simp [hom],hom_full h,hj,?_⟩
  have he (t) : |(hom X none t:ℝ)| ≤ exp b/2 := by
    simpa only [Cube.vertex,sum_empty,add_zero] using hx ∅ t
  intro i t
  cases i with
  | none => linarith only [he t,exp_pos b]
  | some i =>
    have hi := hx {i} t
    simp only [Cube.vertex,sum_singleton,Pi.add_apply,Int.cast_add] at hi
    rw [← add_sub_cancel_left (hom X none t:ℝ) (hom X (some i) t:ℝ)]
    apply (abs_sub _ _).trans
    linarith only [he t,hi]

end Cubes
end FourTerm
