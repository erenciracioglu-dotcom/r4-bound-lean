module

public import FourTermBound.DVCMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- A symmetric nondegenerate system of characters on a finite abelian group. -/
structure Pairing (G : Type) [AddCommGroup G] where
  χ : G → G → ℂ
  symm : ∀ x y, χ x y = χ y x
  add : ∀ x y z, χ x (y+z) = χ x y * χ x z
  norm : ∀ x y, ‖χ x y‖ = 1
  separates : ∀ x, x ≠ 0 → ∃ y, χ x y ≠ 1
namespace Pairing
variable (C : Pairing G) {f g : G → ℂ} {x y z : G}

omit [Fintype G] in
lemma zero (x : G) : C.χ x 0 = 1 := by
  have h : C.χ x 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [C.norm]; norm_num)
  apply mul_left_cancel₀ h
  rw [← C.add,zero_add,mul_one]

omit [Fintype G] in
lemma neg (x y : G) : C.χ x (-y) = conj (C.χ x y) := by
  have h : C.χ x y ≠ 0 := norm_ne_zero_iff.mp (by rw [C.norm]; norm_num)
  apply mul_left_cancel₀ h
  rw [← C.add,add_neg_cancel,C.zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,C.norm]
  simp

omit [Fintype G] in
lemma sub (x y z : G) : C.χ x (y-z) = C.χ x y * conj (C.χ x z) := by
  rw [sub_eq_add_neg,C.add,C.neg]

lemma orthogonal (x : G) : (∑ y, C.χ x y) = if x = 0 then (Fintype.card G:ℂ) else 0 := by
  by_cases hx : x = 0
  · subst x
    simp [show ∀ y, C.χ 0 y = 1 by intro y; rw [C.symm,C.zero]]
  rw [ite_eq_right hx]
  obtain ⟨y,hy⟩ := C.separates x hx
  have he : C.χ x y * (∑ z, C.χ x z) = ∑ z, C.χ x z := by
    simp only [mul_sum,← C.add]
    exact Equiv.sum_comp (Equiv.addLeft y) (C.χ x)
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,he,sub_self] :
    (C.χ x y - 1) * (∑ z, C.χ x z) = 0)).resolve_left (sub_ne_zero.mpr hy)

lemma mean_orthogonal (x y : G) :
    cavg univ (fun z => C.χ x z * conj (C.χ y z)) = if x = y then 1 else 0 := by
  have he (z : G) : C.χ x z * conj (C.χ y z) = C.χ (x-y) z := by
    rw [C.symm x,C.symm y,← C.sub,C.symm]
  simp only [he,cavg,C.orthogonal,sub_eq_zero,card_univ,Complex.ofReal_natCast]
  split
  · exact div_self (by exact_mod_cast (Fintype.card_pos (α:=G)).ne')
  exact zero_div _

end Pairing
end DG
end FourTerm
