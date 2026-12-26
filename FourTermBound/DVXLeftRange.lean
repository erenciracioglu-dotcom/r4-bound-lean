module

public import FourTermBound.DVProductGrowth

@[expose] public section

/-!
# The size of a left factor from the sizes of its four parts

Written by Claude (step C7 for `SampleContacts`, part C7b, the bounds). The
left factor of `window_product` is, at every point of the block, a product
`(x₁ * x₂) * (j₁ + j₂)` in the group of the test: `x₁` the gap of the two
lower orbits, `x₂` the point of the orbit `e` of the structure `Top`, `j₁`
the stacked inserted map at the bounded part of the left variable and `j₂`
the image of the rounded constant (`leftOrbit_at`, `stack_constFract`).
Here the bound of the product is reduced to a common range of the four
parts, with the growth statement of the note on the phases used twice. This
is the form of the condition `values` of `RawBounds`: both parts bounded by
an exponential divided by four.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace DX

variable {d k : ℕ} {F : Test d k} {b : ℝ}

/-- The sum of two points in a range is in the range one higher. -/
lemma inRange_add {x y : Signal.Pair d k} {Rg : ℝ} (hx : Phase.InRange x Rg)
    (hy : Phase.InRange y Rg) : Phase.InRange (x + y) (Rg + 1) := by
  have h2 : 2 * exp Rg ≤ exp (Rg + 1) := by
    rw [exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (1:ℝ)]) (exp_pos Rg).le
  show Bounded (x + y).1 (exp (Rg + 1)) ∧ Bounded (x + y).2 (exp (Rg + 1))
  constructor
  · intro i
    have h : (x + y).1 i = x.1 i + y.1 i := rfl
    rw [h]
    apply (abs_add_le _ _).trans
    linarith only [h2,hx.1 i,hy.1 i]
  · intro j
    have h : (x + y).2 j = x.2 j + y.2 j := rfl
    rw [h]
    apply (abs_add_le _ _).trans
    linarith only [h2,hx.2 j,hy.2 j]

/-- A product of two points times a sum of two points, all four in one
range: both parts of the result are bounded two growth steps higher, in the
form of the condition `values` of `RawBounds`. -/
theorem left_range {x₁ x₂ j₁ j₂ : Signal.Pair d k} {Rg H₁ H₂ : ℝ} (hf : Data F b)
    (hb : b ≤ Rg) (h1 : Phase.InRange x₁ Rg) (h2 : Phase.InRange x₂ Rg)
    (h3 : Phase.InRange j₁ Rg) (h4 : Phase.InRange j₂ Rg) (hH₁ : 8*(Rg+1) ≤ H₁)
    (hH₂ : 8*H₁ ≤ H₂) :
    Bounded (F.G.prod (F.G.prod x₁ x₂) (j₁ + j₂)).1 (exp H₂/4) ∧
      Bounded (F.G.prod (F.G.prod x₁ x₂) (j₁ + j₂)).2 (exp H₂/4) := by
  have hR : 0 ≤ Rg := by linarith only [hf.large,hb]
  have g1 := Phase.growth hf hb (show 8*Rg ≤ H₁ by linarith only [hH₁]) h1 h2
  have q4 : exp H₁/4 ≤ exp H₁ := by linarith only [exp_pos H₁]
  have r1 : Phase.InRange (F.G.prod x₁ x₂) H₁ :=
    ⟨fun i => (g1.1 i).trans q4,fun j => (g1.2 j).trans q4⟩
  have r2 : Phase.InRange (j₁ + j₂) H₁ :=
    (inRange_add h3 h4).expand (by linarith only [hH₁,hR])
  exact Phase.growth hf (show b ≤ H₁ by linarith only [hb,hH₁,hR]) hH₂ r1 r2

end DX
end FourTerm
