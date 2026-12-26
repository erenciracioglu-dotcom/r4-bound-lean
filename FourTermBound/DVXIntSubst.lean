module

public import FourTermBound.DVXIntPoly
public import FourTermBound.DVIntPolys

@[expose] public section

/-!
# Substitutions in integer polynomials, and Astra's lines and quadrics

Written by Claude (step C7 for `SampleContacts`, part a1 of the plan in the
work log). Integer polynomials of degree one and two are stable under
integer affine substitutions. A polynomial in the index of a progression
becomes, after multiplication by a power of the step, a polynomial in the
points themselves (`IntAff.weighted`, `IntQuad.weighted`): this is how the
numerators of the right factor, which are polynomials in the kept index,
become polynomials in the actual coordinates at the price of the step in
the denominator. The last two lemmas write such polynomials as Astra's
`DQ.Line` and `DQ.Quadric` over any index type.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

variable {n k : ℕ} {f : Pt n → ℤ}

lemma IntAff.comp {h : Pt k → ℤ} (hh : IntAff h) {φ : Pt n → Pt k}
    (hφ : ∀ i, IntAff (fun x => φ x i)) : IntAff (fun x => h (φ x)) := by
  obtain ⟨c,a,hh⟩ := hh
  have e : (fun x => h (φ x)) = fun x => c + ∑ i ∈ Finset.univ, a i * φ x i :=
    funext fun x => hh (φ x)
  rw [e]
  exact (IntAff.const c).add (IntAff.sum Finset.univ _ fun i _ => (hφ i).smul (a i))

lemma IntQuad.comp {h : Pt k → ℤ} (hh : IntQuad h) {φ : Pt n → Pt k}
    (hφ : ∀ i, IntAff (fun x => φ x i)) : IntQuad (fun x => h (φ x)) := by
  obtain ⟨c,a,b,hh⟩ := hh
  have e : (fun x => h (φ x)) = fun x => (c + ∑ i ∈ Finset.univ, a i * φ x i) +
      ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, b i j * (φ x i * φ x j) := by
    funext x
    rw [hh (φ x)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [e]
  exact (IntQuad.of_aff ((IntAff.const c).add
      (IntAff.sum Finset.univ _ fun i _ => (hφ i).smul (a i)))).add
    (IntQuad.sum Finset.univ _ fun i _ => IntQuad.sum Finset.univ _ fun j _ =>
      (IntQuad.mul (hφ i) (hφ j)).smul (b i j))

/-- An integer affine function of `x`, times `s`, as an integer affine
function of the variables `s ^ e i * x i` with weights `e i ≤ 1`. -/
lemma IntAff.weighted (hf : IntAff f) (s : ℤ) (e : Fin n → ℕ) (he : ∀ i, e i ≤ 1) :
    ∃ F : Pt n → ℤ, IntAff F ∧ ∀ x : Pt n, F (fun i => s ^ e i * x i) = s * f x := by
  obtain ⟨c,a,hf⟩ := hf
  refine ⟨fun X => s * c + ∑ i, s ^ (1 - e i) * a i * X i,
    ⟨s * c,fun i => s ^ (1 - e i) * a i,fun X => rfl⟩,fun x => ?_⟩
  dsimp only
  rw [hf x]
  have e1 : ∑ i, s ^ (1 - e i) * a i * (s ^ e i * x i) = s * ∑ i, a i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : s ^ (1 - e i) * s ^ e i = s := by
      rw [← pow_add]
      have h1 : 1 - e i + e i = 1 := by
        have := he i
        omega
      rw [h1,pow_one]
    calc s ^ (1 - e i) * a i * (s ^ e i * x i)
        = (s ^ (1 - e i) * s ^ e i) * (a i * x i) := by ring
      _ = s * (a i * x i) := by rw [hp]
  rw [e1]
  ring

/-- An integer quadratic function of `x`, times `s ^ 2`, as an integer
quadratic function of the variables `s ^ e i * x i` with weights `e i ≤ 1`. -/
lemma IntQuad.weighted (hf : IntQuad f) (s : ℤ) (e : Fin n → ℕ) (he : ∀ i, e i ≤ 1) :
    ∃ F : Pt n → ℤ, IntQuad F ∧ ∀ x : Pt n, F (fun i => s ^ e i * x i) = s ^ 2 * f x := by
  obtain ⟨c,a,b,hf⟩ := hf
  refine ⟨fun X => s ^ 2 * c + ∑ i, s ^ (2 - e i) * a i * X i +
      ∑ i, ∑ j, s ^ (2 - e i - e j) * b i j * X i * X j,
    ⟨s ^ 2 * c,fun i => s ^ (2 - e i) * a i,fun i j => s ^ (2 - e i - e j) * b i j,
      fun X => rfl⟩,fun x => ?_⟩
  dsimp only
  rw [hf x]
  have e1 : ∑ i, s ^ (2 - e i) * a i * (s ^ e i * x i) = s ^ 2 * ∑ i, a i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : s ^ (2 - e i) * s ^ e i = s ^ 2 := by
      rw [← pow_add]
      have h1 : 2 - e i + e i = 2 := by
        have := he i
        omega
      rw [h1]
    calc s ^ (2 - e i) * a i * (s ^ e i * x i)
        = (s ^ (2 - e i) * s ^ e i) * (a i * x i) := by ring
      _ = s ^ 2 * (a i * x i) := by rw [hp]
  have e2 : ∑ i, ∑ j, s ^ (2 - e i - e j) * b i j * (s ^ e i * x i) * (s ^ e j * x j) =
      s ^ 2 * ∑ i, ∑ j, b i j * x i * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : s ^ (2 - e i - e j) * s ^ e i * s ^ e j = s ^ 2 := by
      rw [← pow_add,← pow_add]
      have h1 : 2 - e i - e j + e i + e j = 2 := by
        have := he i
        have := he j
        omega
      rw [h1]
    calc s ^ (2 - e i - e j) * b i j * (s ^ e i * x i) * (s ^ e j * x j)
        = (s ^ (2 - e i - e j) * s ^ e i * s ^ e j) * (b i j * x i * x j) := by ring
      _ = s ^ 2 * (b i j * x i * x j) := by rw [hp]
  rw [e1,e2]
  ring

/-- An integer affine function as one of Astra's lines, along a numbering
of the variables. -/
lemma line_of_intAff {α : Type} [Fintype α] (τ : α ≃ Fin n) (hf : IntAff f) :
    ∃ L : DQ.Line α, ∀ y : Pt n, L.eval (fun r => y (τ r)) = f y := by
  obtain ⟨c,a,hf⟩ := hf
  refine ⟨⟨c,fun r => a (τ r)⟩,fun y => ?_⟩
  rw [hf y]
  show c + ∑ r, a (τ r) * y (τ r) = c + ∑ i, a i * y i
  rw [Equiv.sum_comp τ (fun i => a i * y i)]

/-- An integer quadratic function as one of Astra's quadrics. -/
lemma quadric_of_intQuad {α : Type} [Fintype α] (τ : α ≃ Fin n) (hf : IntQuad f) :
    ∃ Qd : DQ.Quadric α, ∀ y : Pt n, Qd.eval (fun r => y (τ r)) = f y := by
  obtain ⟨c,a,b,hf⟩ := hf
  refine ⟨⟨⟨c,fun r => a (τ r)⟩,fun r t => b (τ r) (τ t)⟩,fun y => ?_⟩
  rw [hf y]
  have e2 : ∑ r, ∑ t, b (τ r) (τ t) * y (τ r) * y (τ t) = ∑ i, ∑ j, b i j * y i * y j := by
    rw [← Equiv.sum_comp τ (fun i => ∑ j, b i j * y i * y j)]
    exact Finset.sum_congr rfl fun r _ =>
      Equiv.sum_comp τ (fun j => b (τ r) j * y (τ r) * y j)
  show c + ∑ r, a (τ r) * y (τ r) + ∑ r, ∑ t, b (τ r) (τ t) * y (τ r) * y (τ t) =
    c + ∑ i, a i * y i + ∑ i, ∑ j, b i j * y i * y j
  rw [Equiv.sum_comp τ (fun i => a i * y i),e2]

end DX
end FourTerm
