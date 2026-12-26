module

public import FourTermBound.DVCXExtend

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
open scoped Pointwise
variable {m a b k : ℕ} {r C : ℝ} {H : Pencil a b m} {A : Hess m}

def adjoint (D : Fin b → Vec a) (y : Vec b) : Vec a :=
  fun j => ∑ i, y i * D i j

def basis (i : Fin b) : Vec b := fun j => if i = j then 1 else 0

lemma dot_exact (U : Coefs a b →ₗ[ℝ] ℝ) (y : Vec b) :
    U (0,y) = ∑ i, y i * U (0,basis i) := by
  have he : y = ∑ i, y i • basis i := by
    ext j
    simp [Vec,Finset.sum_apply,basis]
  let V := U.comp (LinearMap.inr ℝ (Vec a) (Vec b))
  have ht := congrArg V he
  simp only [map_sum,map_smul,smul_eq_mul] at ht
  exact ht

/-- Entrywise variant of CX (3). Each low rank approximation to the
corrected pencil bounds the primary coefficients at the same time. -/
structure Adjusts (H : Pencil a b m) (D : Fin b → Vec a) (k : ℕ) (C : ℝ) : Prop where
  charge : ∀ i r, 0 ≤ r → (∀ x y, |H (0,basis i) x y| ≤ r) → ∀ j, |D i j| ≤ C*r
  lower : ∀ (x : Vec a) (y : Vec b) r, 0 ≤ r →
    Low (H (x-adjoint D y,y)) k r → ∀ j, |x j| ≤ C*r

theorem BaseBound.adjust (hc : 0 < C) (h : BaseBound H ((a+b+1)*k) C) :
    ∃ D, Adjusts H D k C := by
  choose U hu hm using extend_one hc h
  let D (i : Fin b) (j : Fin a) := U j (0,basis i)
  refine ⟨D,fun i r hr hh j => hm j _ _ hr (Low.small hh),?_⟩
  intro x y r hr hl j
  have hv : U j (x-adjoint D y,y) = x j := by
    rw [show (x-adjoint D y,y) = (x-adjoint D y,0)+(0,y) by simp,
      map_add,hu,dot_exact,Pi.sub_apply]
    exact sub_add_cancel _ _
  exact (congrArg abs hv.symm).le.trans (hm j _ _ hr hl)

lemma Adjusts.affine {D : Fin b → Vec a} (h : Adjusts H D k C) {i : Fin b}
    (hi : H (0,basis i) = 0) : D i = 0 := by
  funext j
  have hh := h.charge i 0 le_rfl (by simp [hi]) j
  simpa using hh

end CX
end FourTerm
