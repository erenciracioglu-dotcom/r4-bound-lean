module

public import FourTermBound.DVOrdinarySites

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

namespace Presentation
variable {J : Presentation A γ σ}

namespace Geometry
variable (G : J.Geometry χ)

open Cover Cover.Block
variable {s : σ} {h : Mono A.total × γ → ℤ}

def digitAt (L : A.Coeff) (m : Mono A.total) := G.code.digit (nearestAt A L m)
def labelAt (L : A.Coeff) (k : Mono A.total × γ) := G.code.label (nearestAt A L k.1) k.2

def argument (L : A.Coeff) (s : σ) (h : Mono A.total × γ → ℤ) (m : Mono A.total) :=
  G.code.base (centeredAt A L m) (G.words s m) (fun i => h (m,i))

def atRow (J : Presentation A γ σ) (q : Mono A.total → γ → ℝ) (i : γ) :=
  axesInput (A:=A) J.D J.loc i (fun m => q m i)

def costAt (J : Presentation A γ σ) (q : Mono A.total → γ → ℝ) :=
  |J.M.det|^Fintype.card (Mono A.total) * ∏ i, atRow J q i

def term (L : A.Coeff) (s : σ) (h : Mono A.total × γ → ℤ) :=
  J.weight s * ENNReal.ofReal (costAt J (G.argument L s h))

def Live (L : A.Coeff) (s : σ) (h : Mono A.total × γ → ℤ) :=
  J.weight s ≠ 0 ∧ ∀ i, atRow J (G.argument L s h) i ≠ 0

theorem term_live (ht : G.term L s h ≠ 0) : G.Live L s h := by
  constructor
  · intro he
    exact ht (by rw [term,he,zero_mul])
  intro i he
  apply ht
  rw [term,costAt,prod_eq_zero (mem_univ i) he,mul_zero,ENNReal.ofReal_zero,mul_zero]

lemma cost_nn (J : Presentation A γ σ) (q : Mono A.total → γ → ℝ) :
    0 ≤ costAt J q :=
  mul_nonneg (by positivity) (prod_nonneg fun i _ =>
    (allRow (A:=A) J.D (J.loc i)).realInput_nn A.big _)

lemma at_target (hs : G.words s = G.digitAt L) (m) :
    G.argument L s (G.labelAt L) m = J.axes.coords (errorAt A L m) := by
  rw [argument,hs]
  exact G.code.base_identity (centeredAt A L m) (nearestAt A L m)

lemma at_entry (L : A.Coeff) (s : σ) (h : Mono A.total × γ → ℤ) :
    Whole.entry J.M (axesInput (A:=A) J.D J.loc) (J.axes.coordsAt A.b L + J.X s) h =
      costAt J (G.argument L s h) := by
  rw [Whole.entry,costAt,G.position]
  rfl

lemma sum_terms (L : A.Coeff) :
    J.input L = ∑' s, ∑' h, G.term L s h := by
  rw [input,Whole.total]
  simp only [G.at_entry,term,← ENNReal.tsum_mul_left]

end Geometry
end Presentation
end LiftLaw
end DN
end FourTerm
