module

public import FourTermBound.DVXPriorFibre
public import FourTermBound.DVXKeepFactor
public import FourTermBound.DVColumnEstimate

@[expose] public section

/-!
# From close columns at a share of the samples to the coefficient table

Written by Claude (step C4 for `SampleContacts`; the replacement for DH (5)
in section 2 of the DS note). For the path of a sample along the kept
variables, the entry of a line at the column of one kept variable is a
column combination of the two seeds (`close_colSum`). So if one column is
close, with a fixed denominator, at a share of the samples of the actual
law, then `LiftLaw.law_dense` gives for every row and every coordinate a
fraction near the step times the coefficient, and after moving the step
into the denominator this is Astra's `Approximates` for the ranges
`step * U l`, where `U l` is the range of the entries of the second seed in
that column (`law_approximates`).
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
open DN DN.Groups DI.Sample

variable {n m m' f₀ : ℕ}

/-- A line is determined by its values on the axes. -/
lemma line_axes (A₀ : DH.Line n f₀) (x : Pt n) (i : Fin f₀) :
    A₀ x i = ∑ l, (x l : ℝ) * A₀ (axis l) i := by
  calc A₀ x i = A₀ (∑ l, (x l) • axis l) i :=
        congrArg (fun y => A₀ y i) (split_point x)
    _ = ∑ l, (x l : ℝ) * A₀ (axis l) i := by
      rw [map_sum,Finset.sum_apply]
      apply sum_congr rfl
      intro l _
      rw [map_zsmul,Pi.smul_apply,zsmul_eq_mul]

/-- The column of a kept variable in the slopes of a kept path. -/
lemma keepPath_axis (Φ : AffSite n (m + m')) (W : Progressions m) (w₀ : Pt m')
    (j : Fin m) (l : Fin n) :
    motion (keepPath Φ W w₀).1 (axis j) l =
      (W.step:ℤ) * Φ.col l (Fin.castAdd m' j) := by
  show ∑ j', (axis j) j' * ((W.step:ℤ) * Φ.col l (Fin.castAdd m' j')) = _
  rw [sum_eq_single j]
  · simp [axis]
  · intro j' _ hj
    simp [axis,hj]
  · intro h
    exact absurd (mem_univ j) h

/-- A close column gives, for every row outside the free ones, a quantity
within the tolerance of an integer. -/
lemma close_residual_row {M : DK.Frame f₀} {X : DH.Line n f₀} {p₀ N : ℕ} {L : ℝ}
    {j : Fin m} {P₀ : DI.Sample.Path n m} (h : DH.closeColumn M X p₀ N L j P₀)
    (i : Fin f₀) (hi : i ∉ M.free) :
    |residual ((p₀:ℝ) * DH.matrixLine M X (motion P₀.1 (axis j)) i)| ≤
      DD.tolerance L N := by
  obtain ⟨z,hz⟩ := h i hi
  exact (Pack.residual_le _ z).trans hz

/-- Fractions near `s₀` times the coefficients, with ranges `U₀`, are
fractions near the coefficients with ranges `s₀ * U₀`. -/
lemma approx_scale {M : DK.Frame f₀} {X : DH.Line n f₀} {U₀ : Fin n → ℕ} {N s₀ : ℕ}
    {L₁ L₂ : ℝ} (hs : 0 < s₀) (hsl : (s₀:ℝ) ≤ exp L₁) (hL : 8*L₁ ≤ 7*L₂)
    (hL0 : 0 ≤ L₁)
    (h : ∀ i, i ∉ M.free → ∀ l : Fin n, ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp (7*L₁) ∧
      ∃ z : ℤ, (U₀ l:ℝ)*N*|(s₀:ℝ) * DH.matrixLine M X (axis l) i - z/q| ≤
        exp (20*L₁)) :
    DH.Approximates M X (fun l => s₀ * U₀ l) N L₂ := by
  intro i hi l
  obtain ⟨q,hq,hqs,z,hz⟩ := h i hi l
  have hs' : (0:ℝ) < s₀ := by exact_mod_cast hs
  have hs0 : (s₀:ℝ) ≠ 0 := hs'.ne'
  refine ⟨q * s₀,Nat.mul_pos hq hs,?_,z,?_⟩
  · rw [Nat.cast_mul]
    apply (mul_le_mul hqs hsl hs'.le (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hL]
  · show (((s₀ * U₀ l : ℕ)) : ℝ) * N *
        |DH.matrixLine M X (axis l) i - z/((q * s₀ : ℕ) : ℝ)| ≤ exp (20*L₂)
    have e0 : (s₀:ℝ) * ((z:ℝ)/((q:ℝ) * s₀)) = z/q := by
      rw [mul_div_assoc',mul_comm (s₀:ℝ) (z:ℝ),mul_div_mul_right _ _ hs0]
    have e1 : (s₀:ℝ) * DH.matrixLine M X (axis l) i - z/q =
        s₀ * (DH.matrixLine M X (axis l) i - z/((q * s₀ : ℕ) : ℝ)) := by
      rw [Nat.cast_mul,mul_sub,e0]
    have e : (((s₀ * U₀ l : ℕ)) : ℝ) * N *
          |DH.matrixLine M X (axis l) i - z/((q * s₀ : ℕ) : ℝ)| =
        (U₀ l:ℝ)*N*|(s₀:ℝ) * DH.matrixLine M X (axis l) i - z/q| := by
      rw [e1,abs_mul,abs_of_pos hs']
      push_cast
      ring
    rw [e]
    apply hz.trans
    rw [exp_le_exp]
    linarith only [hL,hL0]

variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}

/-- The entry of a line at the column of a kept variable of the path of a
sample is a column combination of the two seeds. -/
lemma close_colSum (R : Spatial A) (σ : Fin (m + m') ≃ Fin A.total)
    (W : Progressions m) (w₀ : Pt m') (j : Fin m) (A₀ : DH.Line I.n f₀) (i : Fin f₀)
    (p₀ : ℕ) :
    (p₀:ℝ) * A₀ (motion (keepPath ((siteOf R).perm σ) W w₀).1 (axis j)) i =
      A.colSum (fun l => (p₀:ℝ) * ((W.step:ℝ) * A₀ (axis l) i))
        (σ (Fin.castAdd m' j)) R.X R.Y := by
  rw [line_axes,mul_sum]
  unfold Chart.colSum
  apply sum_congr rfl
  intro l _
  rw [keepPath_axis]
  show (p₀:ℝ) * ((((W.step:ℤ) * (R.X l (some (σ (Fin.castAdd m' j))) +
      R.Y l (some (σ (Fin.castAdd m' j)))) : ℤ) : ℝ) * A₀ (axis l) i) =
    (p₀:ℝ) * ((W.step:ℝ) * A₀ (axis l) i) *
      ((R.X l (some (σ (Fin.castAdd m' j))) : ℝ) +
        (R.Y l (some (σ (Fin.castAdd m' j))) : ℝ))
  push_cast
  ring

/-- If the column of the kept variable `j` is close with the denominator
`p₀`, for some value of the frozen variables, with weight at least `c₁`
under the actual sampling law, then the lines of the frame have Astra's
coefficient approximations for the ranges `W.step * U l`, where `U l` is the
range of the entries of the second seed in the column of `j`. -/
theorem law_approximates (H : LiftLaw A) (call : Call p C δ w t I f U)
    {M : DK.Frame f₀} {X : DH.Line I.n f₀} (σ : Fin (m + m') ≃ Fin A.total)
    (W : Progressions m) (j : Fin m) {p₀ N : ℕ} {L L₂ bb c₁ : ℝ} (hL : 10 ≤ L)
    (hN : 0 < N) (hn : 20*(L+1) ≤ log N)
    (hu : ∀ l : Fin I.n, N ≤ ⌊A.half false (some (σ (Fin.castAdd m' j))) /
      A.pitch l (some (σ (Fin.castAdd m' j)))⌋₊)
    (hp : 0 < p₀) (hb : (p₀:ℝ) ≤ exp L) (hB : 100 ≤ bb) (hNb : log N ≤ bb)
    (hsize : exp (-(3*(L+1))) + 2*exp (-bb) + exp (14*bb*bb) * exp (-(P p^7)) < c₁)
    (hstep : (W.step:ℝ) ≤ exp (L+1)) (hL₂ : 8*(L+1) ≤ 7*L₂)
    (hc : c₁ ≤ (H.law call).prob (fun R => ∃ w₀ : Pt m',
      DH.closeColumn M X p₀ N L j (keepPath ((siteOf R.R).perm σ) W w₀))) :
    DH.Approximates M X
      (fun l => W.step * ⌊A.half false (some (σ (Fin.castAdd m' j))) /
        A.pitch l (some (σ (Fin.castAdd m' j)))⌋₊) N L₂ := by
  apply approx_scale (U₀ := fun l => ⌊A.half false (some (σ (Fin.castAdd m' j))) /
    A.pitch l (some (σ (Fin.castAdd m' j)))⌋₊) W.positive hstep hL₂
    (by linarith only [hL])
  intro i hi l
  apply H.law_dense call (fun l' => (W.step:ℝ) * DH.matrixLine M X (axis l') i)
    (σ (Fin.castAdd m' j)) l hL hN hn (hu l) hp hb hB hNb hsize
  apply hc.trans
  apply Rule.prob_mono
  rintro R _ ⟨w₀,hw⟩
  have h := close_residual_row hw i hi
  rw [close_colSum R.R σ W w₀ j (DH.matrixLine M X) i p₀] at h
  exact h

end DX
end FourTerm
