module

public import FourTermBound.DVXQuadFloor
public import FourTermBound.DVXStackInsert

@[expose] public section

/-!
# The constant of the stacked variable, with its whole-number parts taken out

Written by Claude (step C7 for `SampleContacts`, part a4 of the plan in the
work log). The stacked variable of a window is a constant that depends on
the frozen variables plus a part that is linear in the kept indices. The
constant (`stackVar ... 0 z`) has a fixed horizontal part and, in its first
central copy, a real polynomial of degree two in the frozen variables whose
coefficients are not bounded by anything. `constShift` is the whole-number
vector, depending on the frozen variables, that takes out the whole-number
parts of the horizontal entries and of every coefficient of that polynomial;
`const_round` says that what is left is `constFract`, whose entries are
fractional parts and polynomials with coefficients between zero and one.
`stack_constFract` computes the stacked inserted map at `constFract`.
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

variable {m m' d k : ℕ}

lemma zero_append_affine (i : Fin (m + m')) :
    FourTerm.Affine (fun z : Pt m' => ((Fin.append (0 : Pt m) z i : ℤ) : ℝ)) := by
  cases i using Fin.addCases with
  | left t => simpa only [Fin.append_left] using
      FourTerm.Affine.const (n:=m') (((0 : Pt m) t : ℤ) : ℝ)
  | right t => simpa only [Fin.append_right] using FourTerm.Affine.coord t

/-- At kept index zero the central term of the recovery is a real
polynomial of degree at most two in the frozen variables. -/
lemma lower_quadratic (G : Law d k) (g h : Orbit (m + m') d k) (i : Fin k) :
    Quadratic (fun z : Pt m' => twoLower G g h 0 z i) := by
  have e : (fun z : Pt m' => twoLower G g h 0 z i) =
      fun z => gapCentral G g h i (Fin.append (0 : Pt m) z) := by
    funext z
    rw [twoLower_eq,oddPart_zero,zero_add]
  rw [e]
  exact (gapCentral_quadratic G g h i).substitute
    (φ := fun z : Pt m' => Fin.append (0 : Pt m) z) zero_append_affine

/-- A polynomial for the central term at kept index zero. -/
def lowerQuad (G : Law d k) (g h : Orbit (m + m') d k) (i : Fin k) : Quad m' :=
  (lower_quadratic G g h i).choose

lemma lowerQuad_eval (G : Law d k) (g h : Orbit (m + m') d k) (i : Fin k) (z : Pt m') :
    (lowerQuad G g h i).eval z = twoLower G g h 0 z i :=
  (lower_quadratic G g h i).choose_spec z

/-- A stacked whole-number vector. -/
def stackOfZ (h : Pt d) (c : Fin (m' + 1) → Pt k) : Pt (d + k * (m' + 1)) :=
  Fin.append h (fun j => c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)

lemma asReal_stackOfZ (h : Pt d) (c : Fin (m' + 1) → Pt k) :
    asReal (stackOfZ h c) = stackOf (asReal h) (fun t => asReal (c t)) := by
  funext x
  cases x using Fin.addCases with
  | left i => simp only [asReal,stackOfZ,stackOf,Fin.append_left]
  | right j => simp only [asReal,stackOfZ,stackOf,Fin.append_right]

lemma stackOf_add (h h' : Vec d) (c c' : Fin (m' + 1) → Vec k) :
    stackOf h c + stackOf h' c' = stackOf (h + h') (fun t => c t + c' t) := by
  funext x
  cases x using Fin.addCases with
  | left i => simp only [Pi.add_apply,stackOf,Fin.append_left]
  | right j => simp only [Pi.add_apply,stackOf,Fin.append_right]

/-- The stacked variable at kept index zero. -/
lemma stackVar_zero (G : Law d k) (g h : Orbit (m + m') d k) (q : ℕ) (θ : Pt m → Vec d)
    (z : Pt m') :
    stackVar G g h q θ 0 z =
      stackOf ((q:ℝ)⁻¹ • θ 0) (Fin.cons (twoLower G g h 0 z) (fun _ => 0)) := by
  simp only [stackVar,Pi.zero_apply,Int.cast_zero,zero_smul,Finset.sum_const_zero,add_zero]

/-- The whole-number vector that takes the whole-number parts out of the
constant of the stacked variable. -/
def constShift (G : Law d k) (g h : Orbit (m + m') d k) (q : ℕ) (θ₀ : Vec d)
    (z : Pt m') : Pt (d + k * (m' + 1)) :=
  stackOfZ (fun i => -⌊(q:ℝ)⁻¹ * θ₀ i⌋)
    (Fin.cons (fun i => -quadFloor (lowerQuad G g h i) z) (fun _ => 0))

/-- The constant of the stacked variable after its whole-number parts are
taken out. -/
def constFract (G : Law d k) (g h : Orbit (m + m') d k) (q : ℕ) (θ₀ : Vec d)
    (z : Pt m') : Vec (d + k * (m' + 1)) :=
  stackOf (fun i => Int.fract ((q:ℝ)⁻¹ * θ₀ i))
    (Fin.cons (fun i => quadFract (lowerQuad G g h i) z) (fun _ => 0))

theorem const_round (G : Law d k) (g h : Orbit (m + m') d k) (q : ℕ) (θ : Pt m → Vec d)
    (z : Pt m') :
    stackVar G g h q θ 0 z + asReal (constShift G g h q (θ 0) z) =
      constFract G g h q (θ 0) z := by
  funext x
  cases x using Fin.addCases with
  | left i =>
    simp only [Pi.add_apply,stackVar_zero,constShift,constFract,asReal,stackOf,stackOfZ,
      Fin.append_left,Pi.smul_apply,smul_eq_mul,Int.cast_neg]
    exact (sub_eq_add_neg _ _).symm
  | right j =>
    obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective j
    cases t using Fin.cases with
    | zero =>
      simp only [Pi.add_apply,stackVar_zero,constShift,constFract,asReal,stackOf,stackOfZ,
        Fin.append_right,Equiv.symm_apply_apply,Fin.cons_zero,Int.cast_neg]
      rw [← lowerQuad_eval G g h i z,quad_split]
      ring
    | succ s =>
      simp only [Pi.add_apply,stackVar_zero,constShift,constFract,asReal,stackOf,stackOfZ,
        Fin.append_right,Equiv.symm_apply_apply,Fin.cons_succ,Pi.zero_apply,Int.cast_zero,
        add_zero]

variable {H₀ : AddSubgroup (Vec k)} {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d}

lemma expand_append (q : ℕ) (K₀ : Vec d →ₗ[ℝ] Vec d) (h : Vec d) (c : Vec k) :
    DH.expand k q K₀ (Fin.append h c) = (K₀ ((q:ℝ) • h),c) := by
  show (K₀ ((q:ℝ) • fun j => Fin.append h c (Fin.castAdd k j)),
    fun j => Fin.append h c (Fin.natAdd d j)) = (K₀ ((q:ℝ) • h),c)
  simp only [Fin.append_left,Fin.append_right]

/-- The stacked inserted map at the rounded constant. -/
lemma stack_constFract (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀)
    (g h : Orbit (m + m') d k) (q : ℕ) (θ₀ : Vec d) (z : Pt m') :
    (stackInsertion z q hi).J (constFract F.G g h q θ₀ z) =
      (K₀ ((q:ℝ) • fun i => Int.fract ((q:ℝ)⁻¹ * θ₀ i)),
        fun i => quadFract (lowerQuad F.G g h i) z) := by
  rw [stackInsertion_apply,constFract,evStack_cons]
  simp only [Fin.cons_zero,Fin.cons_succ,smul_zero,Finset.sum_const_zero,add_zero]
  exact expand_append q K₀ _ _

end DX
end FourTerm
