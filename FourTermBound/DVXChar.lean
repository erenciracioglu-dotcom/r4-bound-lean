module

public import FourTermBound.DVFiniteTransform
public import FourTermBound.DVDBTransform

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DX
open DG ShiftRoth DB
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The characters of a pairing as additive characters. -/
def toChar (C : DG.Pairing G) (ξ : G) : CharG G where
  toFun := C.χ ξ
  map_zero_eq_one' := C.zero ξ
  map_add_eq_mul' := C.add ξ

omit [Fintype G] in
lemma toChar_apply (C : DG.Pairing G) (ξ x : G) : toChar C ξ x = C.χ ξ x := rfl

omit [Fintype G] in
lemma toChar_inj (C : DG.Pairing G) : Function.Injective (toChar C) := by
  intro ξ ξ' he
  by_contra hne
  obtain ⟨y,hy⟩ := C.separates (ξ - ξ') (sub_ne_zero.mpr hne)
  apply hy
  have h1 : C.χ ξ y = C.χ ξ' y := congrArg (fun ψ : CharG G => ψ y) he
  rw [C.symm,C.sub,C.symm y ξ,C.symm y ξ',h1,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    C.norm]
  simp

/-- Every additive character of a finite abelian group is a character of
the pairing. -/
lemma char_exists (C : DG.Pairing G) (χ : CharG G) : ∃ ξ, ∀ x, χ x = C.χ ξ x := by
  have hb := (Fintype.bijective_iff_injective_and_card (toChar C)).mpr
    ⟨toChar_inj C,(AddChar.card_eq (α := G)).symm⟩
  obtain ⟨ξ,hξ⟩ := hb.2 χ
  exact ⟨ξ,fun x => by rw [← hξ]; rfl⟩

/-- Every additive character is the conjugate of a character of the
pairing. -/
lemma char_conj (C : DG.Pairing G) (χ : CharG G) :
    ∃ ξ, ∀ x, χ x = conj (C.χ ξ x) := by
  obtain ⟨ξ₀,h⟩ := char_exists C χ
  refine ⟨-ξ₀,fun x => ?_⟩
  rw [h x,C.symm (-ξ₀) x,C.neg,C.symm x ξ₀,Complex.conj_conj]

omit [Fintype G] in
lemma char_near {C : DG.Pairing G} {χ : CharG G} {ξ : G}
    (h : ∀ x, χ x = conj (C.χ ξ x)) (x y : G) :
    ‖χ x - χ y‖ = ‖C.χ ξ x - C.χ ξ y‖ := by
  rw [h x,h y,← map_sub,Complex.norm_conj]

/-- The transform at an additive character is a coefficient of the
pairing. -/
lemma transform_coeff (C : DG.Pairing G) (d : G → ℝ) {ξ : G} {χ : CharG G}
    (h : ∀ x, χ x = conj (C.χ ξ x)) :
    transform d χ = C.coeff (fun x => (d x : ℂ)) ξ := by
  unfold transform ShiftRoth.coeff Pairing.coeff cavg
  rw [card_univ,Complex.ofReal_natCast]
  exact congrArg (fun s : ℂ => s / (Fintype.card G : ℂ))
    (sum_congr rfl fun x _ => by rw [h x])

end DX
end FourTerm
