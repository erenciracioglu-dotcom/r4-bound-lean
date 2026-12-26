module

public import FourTermBound.DVDeckMixedEntry
public import FourTermBound.DVLiveMask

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

variable {β : Type} [Fintype β]

namespace Presentation
variable {J : Presentation A γ (Tickets A β)}

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

open CoeffRow Cover

open Geometry
variable {s : Tickets A β} {h : Mono A.total × γ → ℤ}
  (hc : H.Columns)

variable {L' : A.Coeff}

variable (hd : H.Rows)

def indexEquiv : γ ⊕ β ≃ Fin A.a :=
  Equiv.ofBijective _ H.equiv

def mock (call : Call p C δ w t I f U) (s : Tickets A β) (u : Mono A.total × γ → ZMod q) :
    DQ.Random.Cube q A.a (rank p) (width p) :=
  fun i j k => Sum.elim (fun a => u (crossPair call A j k, a))
    (fun a => (s a (crossPair call A j k):ZMod q)) (H.indexEquiv.symm i)

include call

lemma mock_left (s : Tickets A β) (u : Mono A.total × γ → ZMod q) (i : γ) (j k) :
    H.mock call s u (H.indexEquiv (.inl i)) j k = u (crossPair call A j k, i) := by
  rw [mock,Equiv.symm_apply_apply]
  rfl

lemma mock_right (s : Tickets A β) (u : Mono A.total × γ → ZMod q) (i : β) (j k) :
    H.mock call s u (H.indexEquiv (.inr i)) j k = (s i (crossPair call A j k):ZMod q) := by
  rw [mock,Equiv.symm_apply_apply]
  rfl

include hc in
theorem mock_agrees (L : A.Coeff) (s h) (hl : G.Live L s h) :
    A.mixedTable call q L = H.mock call s (Rule.negative q h) := by
  funext i j k
  obtain ⟨a,rfl⟩ := H.indexEquiv.surjective i
  have he := H.identifies call hc hl (crossPair call A j k)
  rw [mixed_cross]
  rcases a with a | a
  · rw [H.mock_left,Rule.negative,he.2.1,Geometry.labelAt,Code.label,G.deck]
    rw [Int.cast_neg,neg_neg]
    rfl
  rw [H.mock_right]
  have hz := congrFun he.1 (.inl a)
  rw [H.draws,digitAt,Code.digit,H.sheets] at hz
  exact congrArg (fun n : ℤ => (n:ZMod q)) hz.symm

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
