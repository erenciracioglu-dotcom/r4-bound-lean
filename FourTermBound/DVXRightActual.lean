module

public import FourTermBound.DVXRightPoly
public import FourTermBound.DVXWindowPoints

@[expose] public section

/-!
# From the index variables to the actual coordinates

Written by Claude (step C7 for `SampleContacts`, part a3 of the plan in the
work log). The window statements of DS section 3 use the index of a point
in the kept directions and its offset from the base in the frozen
directions (`indexVar`). The raw form of statement 4 wants polynomials
with integer coefficients in the coordinates of the point itself. On the
support of the progression the two are related by `y = base + step * index`
in the kept directions, so an integer affine function of the index
variables becomes integer affine in `y` after multiplication by the step,
and an integer quadratic one after multiplication by the square of the
step. `actual_pair` puts this together for a rational point: the square of
the step goes into the denominator and the numerators become Astra's
lines and quadrics in the coordinates of the point.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

variable {m m' N : ℕ}

/-- The index variables of a point: its indices in the kept directions and
its offsets from the base in the frozen directions. -/
def indexVar (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (y : Pt N) : Pt (m + m') :=
  Fin.append (keptIndex V σ y) (frozenOffset V σ y)

/-- Weight one on the kept variables and zero on the frozen ones. -/
def keptWeight (m m' : ℕ) : Fin (m + m') → ℕ :=
  Fin.append (fun _ : Fin m => 1) (fun _ : Fin m' => 0)

lemma keptWeight_le (i : Fin (m + m')) : keptWeight m m' i ≤ 1 := by
  cases i using Fin.addCases with
  | left j => simp only [keptWeight,Fin.append_left,le_refl]
  | right t => simp only [keptWeight,Fin.append_right,zero_le]

/-- On the support, the weighted index variables are the coordinates of the
point measured from the base. -/
lemma weighted_index (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) {y : Pt N}
    (hy : y ∈ V.support) :
    (fun i => (V.step:ℤ) ^ keptWeight m m' i * indexVar V σ y i) =
      fun i => y (σ i) - V.base (σ i) := by
  obtain ⟨-,hp⟩ := idx_spec V hy
  funext i
  have hi : V.base (σ i) + V.step * idx V y (σ i) = y (σ i) := congrFun hp (σ i)
  cases i using Fin.addCases with
  | left j =>
    simp only [keptWeight,indexVar,Fin.append_left,pow_one]
    rw [← hi]
    show (V.step:ℤ) * idx V y (σ (Fin.castAdd m' j)) = _
    ring
  | right t =>
    simp only [keptWeight,indexVar,Fin.append_right,pow_zero,one_mul]
    rw [← hi]
    show (V.step:ℤ) * idx V y (σ (Fin.natAdd m t)) = _
    ring

lemma shift_intAff (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (i : Fin (m + m')) :
    IntAff (fun y : Pt N => y (σ i) - V.base (σ i)) := by
  have e : (fun y : Pt N => y (σ i) - V.base (σ i)) =
      fun y => y (σ i) + (-V.base (σ i)) := by
    funext y
    ring
  rw [e]
  exact (IntAff.coord (σ i)).add (IntAff.const _)

/-- An integer affine function of the index variables, times the step, is an
integer affine function of the point on the support. -/
theorem actual_intAff (V : Progressions N) (σ : Fin (m + m') ≃ Fin N)
    {f : Pt (m + m') → ℤ} (hf : IntAff f) :
    ∃ F₁ : Pt N → ℤ, IntAff F₁ ∧
      ∀ y ∈ V.support, F₁ y = (V.step:ℤ) * f (indexVar V σ y) := by
  obtain ⟨F₀,hF,hw⟩ := hf.weighted (V.step:ℤ) (keptWeight m m') keptWeight_le
  refine ⟨fun y => F₀ (fun i => y (σ i) - V.base (σ i)),
    IntAff.comp (φ := fun y i => y (σ i) - V.base (σ i)) hF (shift_intAff V σ),
    fun y hy => ?_⟩
  dsimp only
  rw [← weighted_index V σ hy]
  exact hw _

/-- An integer quadratic function of the index variables, times the square
of the step, is an integer quadratic function of the point on the support. -/
theorem actual_intQuad (V : Progressions N) (σ : Fin (m + m') ≃ Fin N)
    {f : Pt (m + m') → ℤ} (hf : IntQuad f) :
    ∃ F₁ : Pt N → ℤ, IntQuad F₁ ∧
      ∀ y ∈ V.support, F₁ y = (V.step:ℤ) ^ 2 * f (indexVar V σ y) := by
  obtain ⟨F₀,hF,hw⟩ := hf.weighted (V.step:ℤ) (keptWeight m m') keptWeight_le
  refine ⟨fun y => F₀ (fun i => y (σ i) - V.base (σ i)),
    IntQuad.comp (φ := fun y i => y (σ i) - V.base (σ i)) hF (shift_intAff V σ),
    fun y hy => ?_⟩
  dsimp only
  rw [← weighted_index V σ hy]
  exact hw _

/-- A rational point whose numerators are integer polynomials in the index
variables is, on the support, a rational point whose numerators are lines
and quadrics in the coordinates of the point; the denominator is multiplied
by the square of the step. -/
theorem actual_pair {α : Type} [Fintype α] (τ : α ≃ Fin N) (V : Progressions N)
    (σ : Fin (m + m') ≃ Fin N) {d k : ℕ} {hor : Pt (m + m') → Pt d}
    {cen : Pt (m + m') → Pt k} (hh : ∀ i, IntAff (fun x => hor x i))
    (hq : ∀ j, IntQuad (fun x => cen x j)) (D : ℕ) :
    ∃ (X : Fin d → DQ.Line α) (Y : Fin k → DQ.Quadric α), ∀ y ∈ V.support,
      DQ.pair D (hor (indexVar V σ y)) (cen (indexVar V σ y)) =
        DQ.pair (V.step ^ 2 * D) (fun i => (X i).eval (fun r => y (τ r)))
          (fun j => (Y j).eval (fun r => y (τ r))) := by
  have h1 : ∀ i, ∃ L : DQ.Line α, ∀ y ∈ V.support,
      L.eval (fun r => y (τ r)) = (V.step:ℤ) ^ 2 * hor (indexVar V σ y) i := by
    intro i
    obtain ⟨F₁,hF,hv⟩ := actual_intAff V σ (hh i)
    obtain ⟨L,hL⟩ := line_of_intAff τ (hF.smul (V.step:ℤ))
    refine ⟨L,fun y hy => ?_⟩
    rw [hL y,hv y hy]
    ring
  have h2 : ∀ j, ∃ Qd : DQ.Quadric α, ∀ y ∈ V.support,
      Qd.eval (fun r => y (τ r)) = (V.step:ℤ) ^ 2 * cen (indexVar V σ y) j := by
    intro j
    obtain ⟨F₁,hF,hv⟩ := actual_intQuad V σ (hq j)
    obtain ⟨Qd,hQ⟩ := quadric_of_intQuad τ hF
    exact ⟨Qd,fun y hy => (hQ y).trans (hv y hy)⟩
  choose X hX using h1
  choose Y hY using h2
  refine ⟨X,Y,fun y hy => ?_⟩
  have e1 : DQ.times (V.step ^ 2) (hor (indexVar V σ y)) =
      fun i => (X i).eval (fun r => y (τ r)) := by
    funext i
    simp only [DQ.times,Nat.cast_pow]
    exact (hX i y hy).symm
  have e2 : DQ.times (V.step ^ 2) (cen (indexVar V σ y)) =
      fun j => (Y j).eval (fun r => y (τ r)) := by
    funext j
    simp only [DQ.times,Nat.cast_pow]
    exact (hY j y hy).symm
  rw [← pair_scale (pow_pos V.positive 2) (hor (indexVar V σ y)) (cen (indexVar V σ y)),
    e1,e2]

end DX
end FourTerm
