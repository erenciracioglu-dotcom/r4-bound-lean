module

public import FourTermBound.DVXRowPhase
public import FourTermBound.DVPhasePair

@[expose] public section

/-!
# The pivot rows of a window agree with their partner frequencies

Written by Claude (step C6 for `SampleContacts`; DS section 4, "For each
selected row the geometric sum bound on (7) says ... HD + Ξ V_v = N + S" and
formula (8)). Take a frame `S` of pivot rows of a window and, for every
pivot row, a partner frequency in the site variables and a frozen value at
which the affine phase `rowAffine` of the row is strong. Astra's
`Phase.parts` splits the slopes of each such phase into a slow part and a
fraction. At an arbitrary point of the window the row value of the linear
part of the stacked variable plus the partner frequency at the site is then

  (slow part at the kept index) + (fraction at the kept index)
    + (a real affine function of the frozen variables),

and the last term is split by rounding its coefficients, as in section 3.
This is Astra's relation `agrees` on the whole support of the window, for
the linear part `windowLin` of the stacked variable.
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

variable {n m m' d k N : ℕ} {H₀ : AddSubgroup (Vec k)}

/-- The whole-number part of an affine function, coefficient by coefficient. -/
def intPart (α : ℝ) (β : Fin m' → ℝ) (zo : Pt m') : ℝ :=
  (⌊α⌋ : ℝ) + ∑ t, (⌊β t⌋ : ℝ) * (zo t : ℝ)

/-- What is left of an affine function after `intPart`. -/
def fracPart (α : ℝ) (β : Fin m' → ℝ) (zo : Pt m') : ℝ :=
  Int.fract α + ∑ t, Int.fract (β t) * (zo t : ℝ)

lemma int_frac (α : ℝ) (β : Fin m' → ℝ) (zo : Pt m') :
    fracPart α β zo + intPart α β zo = α + ∑ t, β t * (zo t : ℝ) := by
  have h2 : ∑ t, β t * (zo t : ℝ) =
      ∑ t, Int.fract (β t) * (zo t : ℝ) + ∑ t, (⌊β t⌋ : ℝ) * (zo t : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← add_mul,Int.fract_add_floor]
  unfold fracPart intPart
  rw [h2]
  linarith only [Int.fract_add_floor α]

lemma intPart_integer (α : ℝ) (β : Fin m' → ℝ) (zo : Pt m') :
    ∃ z : ℤ, intPart α β zo = (z : ℝ) :=
  ⟨⌊α⌋ + ∑ t, ⌊β t⌋ * zo t,by
    unfold intPart
    push_cast
    rfl⟩

lemma fracPart_bound (α : ℝ) (β : Fin m' → ℝ) (zo : Pt m') :
    |fracPart α β zo| ≤ 1 + ∑ t, |(zo t : ℝ)| := by
  unfold fracPart
  refine (abs_add_le _ _).trans (add_le_add ?_
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)))
  · rw [abs_of_nonneg (Int.fract_nonneg α)]
    exact (Int.fract_lt_one α).le
  · rw [abs_mul,abs_of_nonneg (Int.fract_nonneg (β t))]
    exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one (β t)).le

lemma rowValue_sum {D M : ℕ} (u : Pt D) (a : Fin M → ℝ) (s : Fin M → Vec D) :
    rowValue u (∑ j, a j • s j) = ∑ j, a j * rowValue u (s j) := by
  have h := rowValue_affine u 0 a s
  rw [zero_add] at h
  rw [h]
  have h0 : rowValue u (0 : Vec D) = 0 := by simp [rowValue]
  rw [h0,zero_add]

/-- The coefficient of a frozen variable in a site frequency. -/
def frozenCoef (σ : Fin (m + m') ≃ Fin N) (Φ : AffSite n N) (ξ₁ : Fin n → ℝ)
    (t' : Fin m') : ℝ :=
  pullFreq Φ ξ₁ (σ (Fin.natAdd m t'))

/-- A site frequency at the site of the corner of a progression. -/
def cornerValue (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) (Φ : AffSite n N)
    (ξ₁ : Fin n → ℝ) : ℝ :=
  ∑ i, ξ₁ i * (Φ.base i : ℝ) +
    ∑ l, pullFreq Φ ξ₁ (σ (Fin.castAdd m' l)) * (V.base (σ (Fin.castAdd m' l)) : ℝ) +
    ∑ t', pullFreq Φ ξ₁ (σ (Fin.natAdd m t')) * ((Groups.tail (restrict V σ)).base t' : ℝ)

/-- A site frequency at the site of a point of a progression, in terms of
the kept index and the frozen offset of the point. -/
lemma dot_point (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) (Φ : AffSite n N)
    (ξ₁ : Fin n → ℝ) {y : Pt N} (hy : y ∈ V.support) :
    ∑ t, ξ₁ t * (Φ.eval y t : ℝ) =
      cornerValue σ V Φ ξ₁ +
        ∑ l, (keptIndex V σ y l : ℝ) *
          ((V.step : ℝ) * pullFreq Φ ξ₁ (σ (Fin.castAdd m' l))) +
        ∑ t', frozenCoef σ Φ ξ₁ t' * (frozenOffset V σ y t' : ℝ) := by
  have e : ∑ t, ξ₁ t * (Φ.eval (slicePoint V σ (keptIndex V σ y)
      ((Groups.tail (restrict V σ)).base + frozenOffset V σ y)) t : ℝ) =
      cornerValue σ V Φ ξ₁ +
        ∑ l, (keptIndex V σ y l : ℝ) *
          ((V.step : ℝ) * pullFreq Φ ξ₁ (σ (Fin.castAdd m' l))) +
        ∑ t', frozenCoef σ Φ ξ₁ t' * (frozenOffset V σ y t' : ℝ) := by
    rw [dot_eval,lin_slicePoint]
    have e3 : ∑ t' : Fin m', pullFreq Φ ξ₁ (σ (Fin.natAdd m t')) *
        ((((Groups.tail (restrict V σ)).base + frozenOffset V σ y) t' : ℤ) : ℝ) =
        ∑ t', pullFreq Φ ξ₁ (σ (Fin.natAdd m t')) *
            ((Groups.tail (restrict V σ)).base t' : ℝ) +
          ∑ t', frozenCoef σ Φ ξ₁ t' * (frozenOffset V σ y t' : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t' _ => ?_
      unfold frozenCoef
      rw [Pi.add_apply]
      push_cast
      ring
    rw [e3]
    unfold cornerValue
    ring
  rw [← point_slice V σ hy] at e
  exact e

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}

section window
variable (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) {g : Orbit N d k}
  {Φ : AffSite n N}
  (T₀ : DH.Top F H₀ (Groups.head (restrict V σ)).box L gs K₀ q
    (keepPath (Φ.perm σ) (Groups.head (restrict V σ)) (Groups.tail (restrict V σ)).base)
    (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ))
      (Groups.tail (restrict V σ)).base))
  (S : DK.Frame (d + k * (m' + 1)))
  (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ) (wf : Fin (d + k * (m' + 1)) → Pt m')

/-- The affine phases of the pivot rows; zero at the free rows. -/
def rowEquation (j : Fin (d + k * (m' + 1))) :
    Pt (Groups.head (restrict V σ)).box.n → ℝ :=
  if j ∈ S.free then 0 else rowAffine σ V T₀ (S.M j) (ξ j) (wf j)

/-- Astra's splitting of slopes, for all pivot rows. -/
lemma rowEquation_parts {Ls : ℝ} (hL : 0 ≤ Ls)
    (hstr : ∀ j, j ∉ S.free → Phase.Strong (Groups.head (restrict V σ)).box Ls
      (rowAffine σ V T₀ (S.M j) (ξ j) (wf j))) :
    Nonempty (∀ j, Phase.Parts (Groups.head (restrict V σ)).box Ls
      (rowEquation σ V T₀ S ξ wf j)) := by
  apply Nonempty.intro
  intro j
  apply Classical.choice
  unfold rowEquation
  split
  · exact Phase.dummy hL
  · exact Phase.parts (rowAffine_affine σ V T₀ _ _ _) (hstr j (by assumption))

/-- The partner frequencies at the site of a point. -/
def agreeY (Φ : AffSite n N) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ) (y : Pt N) :
    Vec (d + k * (m' + 1)) :=
  fun j => ∑ t, ξ j t * (Φ.eval y t : ℝ)

variable {Ls : ℝ}
  (P : ∀ j, Phase.Parts (Groups.head (restrict V σ)).box Ls (rowEquation σ V T₀ S ξ wf j))

/-- The slow parts: Astra's slow part at the kept index, plus the remainder
of the rounding in the frozen variables. -/
def agreeE (y : Pt N) : Vec (d + k * (m' + 1)) :=
  fun j => Phase.error P (keptIndex V σ y) j +
    fracPart (cornerValue σ V Φ (ξ j)) (frozenCoef σ Φ (ξ j)) (frozenOffset V σ y)

/-- The rational parts: Astra's fraction at the kept index, plus a whole
number that is an affine function of the frozen variables. -/
def agreeN (y : Pt N) : Vec (d + k * (m' + 1)) :=
  fun j => Phase.rational P (keptIndex V σ y) j +
    intPart (cornerValue σ V Φ (ξ j)) (frozenCoef σ Φ (ξ j)) (frozenOffset V σ y)

/-- DS section 4, the relation behind (8), on the whole support of the
window: Astra's `agrees` for the linear part of the stacked variable. -/
theorem window_agree :
    Signal.Selection.agrees S V.support (windowLin σ V T₀) (agreeY Φ ξ)
      (agreeE σ V T₀ S ξ wf P) (agreeN σ V T₀ S ξ wf P) := by
  intro y hy j hj
  have hdec := Phase.decomposition P (keptIndex V σ y) j
  have hsm : Phase.smooth P (keptIndex V σ y) j =
      rowEquation σ V T₀ S ξ wf j 0 + Phase.error P (keptIndex V σ y) j := rfl
  have hg : rowEquation σ V T₀ S ξ wf j = rowAffine σ V T₀ (S.M j) (ξ j) (wf j) := by
    unfold rowEquation
    exact ite_eq_right hj
  have h1 : rowEquation σ V T₀ S ξ wf j (keptIndex V σ y) =
      rowBase σ V T₀ (S.M j) (ξ j) (wf j) +
        ∑ l, rowSlope σ V T₀ (S.M j) (ξ j) l * (keptIndex V σ y l : ℝ) := by
    rw [hg]
    exact rowAffine_formula σ V T₀ _ _ _ _
  have h0 : rowEquation σ V T₀ S ξ wf j 0 = rowBase σ V T₀ (S.M j) (ξ j) (wf j) := by
    rw [hg,rowAffine_formula]
    simp
  have hS : ∑ l, rowSlope σ V T₀ (S.M j) (ξ j) l * (keptIndex V σ y l : ℝ) =
      ∑ l, (keptIndex V σ y l : ℝ) * rowValue (S.M j) (windowSlope σ V T₀ l) +
        ∑ l, (keptIndex V σ y l : ℝ) *
          ((V.step : ℝ) * pullFreq Φ (ξ j) (σ (Fin.castAdd m' l))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold rowSlope
    ring
  have hlin : rowValue (S.M j) (windowLin σ V T₀ y) =
      ∑ l, (keptIndex V σ y l : ℝ) * rowValue (S.M j) (windowSlope σ V T₀ l) :=
    rowValue_sum _ _ _
  have hY := dot_point σ V Φ (ξ j) hy
  have hif := int_frac (cornerValue σ V Φ (ξ j)) (frozenCoef σ Φ (ξ j))
    (frozenOffset V σ y)
  show rowValue (S.M j) (windowLin σ V T₀ y) + ∑ t, ξ j t * (Φ.eval y t : ℝ) =
    (Phase.error P (keptIndex V σ y) j +
        fracPart (cornerValue σ V Φ (ξ j)) (frozenCoef σ Φ (ξ j)) (frozenOffset V σ y)) +
      (Phase.rational P (keptIndex V σ y) j +
        intPart (cornerValue σ V Φ (ξ j)) (frozenCoef σ Φ (ξ j)) (frozenOffset V σ y))
  linarith only [hdec,hsm,h1,h0,hS,hlin,hY,hif]

end window

end DX
end FourTerm
