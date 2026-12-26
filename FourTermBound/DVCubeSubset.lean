module

public import FourTermBound.DVCubeRead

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
variable {m : ℕ} {p : Fin m → Fin n}

def select (X : Data n j) (p : Fin m → Fin n) : Data m j := fun i t => X i (p t)

lemma full_of_select (h : Full (select X p)) : Full X := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun f t => f (p t)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact LinearIndependent.of_comp L h

def push (p : Fin m → Fin n) (a : Var m → ℤ) : Var n → ℤ :=
  ∑ s, a s • unitAt (s.map p)

lemma push_dual (X : Data n j) (p : Fin m → Fin n) (a : Var m → ℤ) (l : Var j) :
    coord (hom X l) (push p a) = coord (hom (select X p) l) a := by
  simp only [push,map_sum,map_zsmul,unit]
  change _ = dotInt a _
  unfold dotInt
  apply sum_congr rfl
  rintro (_|i) _ <;> simp [hom,select]

lemma transfer (h : Duals (select X p) q) : Duals X q := by
  obtain ⟨η,hη⟩ := h
  exact ⟨fun i => push p (η i),hη.nz,fun i l => (push_dual _ _ _ _).trans (hη.dual _ _)⟩

/-- DM (3) with any subcollection, including just the extra columns in DO. -/
theorem subset_cover (h : Full (select X p)) :
    0 < index (select X p) ∧ Full X ∧
    Covers (linear X).range (index (select X p)^2) ∧
    Covers (square X).range (index (select X p)^2) := by
  have he := transfer (index_duals h)
  exact ⟨index_pos h,full_of_select h,by rw [sq]; exact (linear_cover he).mult _,square_cover he⟩

theorem subset_index (hj : j ≤ 3) (h : Full (select X p)) :
    (linear X).range.index ∣ index (select X p) ^ (2*(j+1)) ∧
    (square X).range.index ∣ index (select X p) ^ (2*(1+j+j.choose 2)) := by
  obtain ⟨_,_,h₁,h₂⟩ := subset_cover h
  rw [pow_mul,pow_mul,← pos_card hj]
  exact ⟨by simpa only [Var,Fintype.card_option,Fintype.card_fin] using h₁.index_dvd,h₂.index_dvd⟩

end Cubes
end FourTerm
