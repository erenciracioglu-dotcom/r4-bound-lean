module

public import FourTermBound.DVAffine

@[expose] public section

/-!
# Integer polynomials of degree one and two on integer points

Written by Claude (step C7 for `SampleContacts`, part a1 of the plan in the
work log). The right factor of the raw form of statement 4 has numerators
that are polynomials with integer coefficients, of degree one in the
horizontal part and of degree two in the central part. `IntAff` and
`IntQuad` are these two classes for functions on integer points, with the
closure rules needed to build the numerators. Two criteria connect them
with real polynomials: an integer-valued function that is a real affine
function has integer coefficients, and twice an integer-valued function
that is a real quadratic polynomial has integer coefficients (the factor
two cannot be avoided: x(x-1)/2 is integer-valued).
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

variable {n : ℕ} {f g : Pt n → ℤ}

/-- An affine function with integer coefficients. -/
def IntAff (f : Pt n → ℤ) : Prop :=
  ∃ (c : ℤ) (a : Fin n → ℤ), ∀ x, f x = c + ∑ i, a i * x i

/-- A polynomial of degree at most two with integer coefficients. -/
def IntQuad (f : Pt n → ℤ) : Prop :=
  ∃ (c : ℤ) (a : Fin n → ℤ) (b : Fin n → Fin n → ℤ),
    ∀ x, f x = c + ∑ i, a i * x i + ∑ i, ∑ j, b i j * x i * x j

namespace IntAff

lemma const (c : ℤ) : IntAff (fun _ : Pt n => c) :=
  ⟨c,0,fun x => by simp⟩

lemma add (hf : IntAff f) (hg : IntAff g) : IntAff (fun x => f x + g x) := by
  obtain ⟨c,a,hf⟩ := hf
  obtain ⟨c',a',hg⟩ := hg
  refine ⟨c + c',fun i => a i + a' i,fun x => ?_⟩
  dsimp only
  have e : ∑ i, (a i + a' i) * x i = ∑ i, a i * x i + ∑ i, a' i * x i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
  rw [hf,hg,e]
  ring

lemma smul (hf : IntAff f) (t : ℤ) : IntAff (fun x => t * f x) := by
  obtain ⟨c,a,hf⟩ := hf
  refine ⟨t * c,fun i => t * a i,fun x => ?_⟩
  dsimp only
  have e : ∑ i, t * a i * x i = t * ∑ i, a i * x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [hf,e]
  ring

lemma sum {ι : Type} (s : Finset ι) (F : ι → Pt n → ℤ) (h : ∀ i ∈ s, IntAff (F i)) :
    IntAff (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (n:=n) 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- An additive map to the integers is linear with integer coefficients. -/
lemma of_hom (φ : Pt n →+ ℤ) : IntAff (fun x => φ x) := by
  refine ⟨0,fun i => φ (axis i),fun x => ?_⟩
  dsimp only
  have he := congrArg φ (split_point x)
  rw [map_sum] at he
  simp only [map_zsmul] at he
  rw [zero_add]
  exact he.trans (Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul,mul_comm])

lemma coord (i : Fin n) : IntAff (fun x : Pt n => x i) :=
  ⟨0,Pi.single i 1,fun x => by simp [Pi.single_apply]⟩

end IntAff

namespace IntQuad

lemma of_aff (hf : IntAff f) : IntQuad f := by
  obtain ⟨c,a,hf⟩ := hf
  exact ⟨c,a,0,fun x => by rw [hf]; simp⟩

lemma add (hf : IntQuad f) (hg : IntQuad g) : IntQuad (fun x => f x + g x) := by
  obtain ⟨c,a,b,hf⟩ := hf
  obtain ⟨c',a',b',hg⟩ := hg
  refine ⟨c + c',fun i => a i + a' i,fun i j => b i j + b' i j,fun x => ?_⟩
  dsimp only
  have e : ∑ i, (a i + a' i) * x i = ∑ i, a i * x i + ∑ i, a' i * x i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
  have e2 : ∑ i, ∑ j, (b i j + b' i j) * x i * x j =
      ∑ i, ∑ j, b i j * x i * x j + ∑ i, ∑ j, b' i j * x i * x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hf,hg,e,e2]
  ring

lemma smul (hf : IntQuad f) (t : ℤ) : IntQuad (fun x => t * f x) := by
  obtain ⟨c,a,b,hf⟩ := hf
  refine ⟨t * c,fun i => t * a i,fun i j => t * b i j,fun x => ?_⟩
  dsimp only
  have e : ∑ i, t * a i * x i = t * ∑ i, a i * x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  have e2 : ∑ i, ∑ j, t * b i j * x i * x j = t * ∑ i, ∑ j, b i j * x i * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hf,e,e2]
  ring

lemma sum {ι : Type} (s : Finset ι) (F : ι → Pt n → ℤ) (h : ∀ i ∈ s, IntQuad (F i)) :
    IntQuad (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using of_aff (IntAff.const (n:=n) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The product of two integer affine functions. -/
lemma mul (hf : IntAff f) (hg : IntAff g) : IntQuad (fun x => f x * g x) := by
  obtain ⟨c,a,hf⟩ := hf
  obtain ⟨c',a',hg⟩ := hg
  refine ⟨c * c',fun i => c * a' i + c' * a i,fun i j => a i * a' j,fun x => ?_⟩
  dsimp only
  have e : (∑ i, a i * x i) * (∑ j, a' j * x j) = ∑ i, ∑ j, a i * a' j * x i * x j := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, (c * a' i + c' * a i) * x i =
      c * ∑ i, a' i * x i + c' * ∑ i, a i * x i := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hf,hg,e2,← e]
  ring

end IntQuad

lemma sum_single (h : Fin n → ℝ) (i : Fin n) :
    ∑ a, h a * (((axis i : Pt n) a : ℤ) : ℝ) = h i := by
  simp [axis,Pi.single_apply]

/-- An integer-valued function that is a real affine function has integer
coefficients. -/
theorem intAff_of_real {c : ℝ} {a : Fin n → ℝ}
    (h : ∀ x, (f x : ℝ) = c + ∑ i, a i * (x i : ℝ)) : IntAff f := by
  have h0 : (f 0 : ℝ) = c := by
    rw [h]
    simp
  have h1 (i : Fin n) : (f (axis i) : ℝ) = c + a i := by
    rw [h,sum_single]
  refine ⟨f 0,fun i => f (axis i) - f 0,fun x => ?_⟩
  dsimp only
  have ha (i : Fin n) : ((f (axis i) - f 0 : ℤ) : ℝ) = a i := by
    rw [Int.cast_sub,h1,h0]
    ring
  have key : (f x : ℝ) = (f 0 : ℝ) + ∑ i, ((f (axis i) - f 0 : ℤ) : ℝ) * (x i : ℝ) := by
    simp only [ha]
    rw [h x,h0]
  exact_mod_cast key

lemma quad_zero (Q : Quad n) : Q.eval 0 = Q.c := by
  unfold Quad.eval
  simp

lemma quad_one (Q : Quad n) (i : Fin n) : Q.eval (axis i) = Q.c + Q.l i + Q.q i i := by
  unfold Quad.eval
  simp only [sum_single]

lemma quad_two (Q : Quad n) (i j : Fin n) :
    Q.eval (axis i + axis j) =
      Q.c + (Q.l i + Q.l j) + (Q.q i i + Q.q j i + (Q.q i j + Q.q j j)) := by
  unfold Quad.eval
  simp only [Pi.add_apply,Int.cast_add,mul_add,add_mul,Finset.sum_add_distrib,sum_single]

/-- Twice an integer-valued function that is a real polynomial of degree at
most two has integer coefficients. -/
theorem intQuad_of_real (Q : Quad n) (h : ∀ x, (f x : ℝ) = Q.eval x) :
    IntQuad (fun x => 2 * f x) := by
  have h0 : (f 0 : ℝ) = Q.c := by rw [h,quad_zero]
  have h1 (i : Fin n) : (f (axis i) : ℝ) = Q.c + Q.l i + Q.q i i := by rw [h,quad_one]
  have h2 (i j : Fin n) : (f (axis i + axis j) : ℝ) =
      Q.c + (Q.l i + Q.l j) + (Q.q i i + Q.q j i + (Q.q i j + Q.q j j)) := by
    rw [h,quad_two]
  refine ⟨2 * f 0,fun i => 4 * f (axis i) - f (axis i + axis i) - 3 * f 0,
    fun i j => f (axis i + axis j) - f (axis i) - f (axis j) + f 0,fun x => ?_⟩
  dsimp only
  have ha (i : Fin n) :
      ((4 * f (axis i) - f (axis i + axis i) - 3 * f 0 : ℤ) : ℝ) = 2 * Q.l i := by
    push_cast
    rw [h1,h2,h0]
    ring
  have hb (i j : Fin n) :
      ((f (axis i + axis j) - f (axis i) - f (axis j) + f 0 : ℤ) : ℝ) =
        Q.q i j + Q.q j i := by
    push_cast
    rw [h2,h1,h1,h0]
    ring
  have hsw : ∑ i, ∑ j, Q.q j i * (x i : ℝ) * (x j : ℝ) =
      ∑ i, ∑ j, Q.q i j * (x i : ℝ) * (x j : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have key : (2:ℝ) * (f x : ℝ) = 2 * (f 0 : ℝ) +
      ∑ i, ((4 * f (axis i) - f (axis i + axis i) - 3 * f 0 : ℤ) : ℝ) * (x i : ℝ) +
      ∑ i, ∑ j, ((f (axis i + axis j) - f (axis i) - f (axis j) + f 0 : ℤ) : ℝ) *
        (x i : ℝ) * (x j : ℝ) := by
    simp only [ha,hb]
    rw [h x,h0]
    unfold Quad.eval
    have e1 : ∑ i, 2 * Q.l i * (x i : ℝ) = 2 * ∑ i, Q.l i * (x i : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    have e2 : ∑ i, ∑ j, (Q.q i j + Q.q j i) * (x i : ℝ) * (x j : ℝ) =
        2 * ∑ i, ∑ j, Q.q i j * (x i : ℝ) * (x j : ℝ) := by
      have e3 : ∑ i, ∑ j, (Q.q i j + Q.q j i) * (x i : ℝ) * (x j : ℝ) =
          ∑ i, ∑ j, Q.q i j * (x i : ℝ) * (x j : ℝ) +
            ∑ i, ∑ j, Q.q j i * (x i : ℝ) * (x j : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e3,hsw]
      ring
    rw [e1,e2]
    ring
  exact_mod_cast key

end DX
end FourTerm
