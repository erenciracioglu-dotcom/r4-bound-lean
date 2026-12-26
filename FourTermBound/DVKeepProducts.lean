module

public import FourTermBound.DVRetainedRows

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


open CoeffRow
variable (D : Products p A.a (DS.rest p A.a))

def pairMono (i : Fin A.a) (k : Fin (realPairs p)) :=
  mon (some (A.paired (D.row i k))) (some (A.paired (D.col i k)))

lemma is_pair (i : Fin A.a) (k : Fin (realPairs p)) :
    (allRow (A:=A) D i).designated (pairMono (A:=A) D i k) := ⟨k,rfl⟩

/-- DR (1), with the actual coefficients of this particular input.
The locations of the pairs are chosen before the draw. -/
def Tracks (A : Chart p w U) (D : Products p A.a (DS.rest p A.a)) (L : A.Coeff) :=
  (∀ i, D.c i = realized A L i (mon none none)) ∧
    ∀ i k, D.coeff i k = realized A L i (pairMono (A:=A) D i k) * (T p:ℝ)^2

def keep (hl : FitsProducts A D L) : Products p A.a (DS.rest p A.a) where
  row := D.row
  col := D.col
  rows := D.rows
  cols := D.cols
  disjoint := D.disjoint
  c i := realized A L i (mon none none)
  coeff i k := realized A L i (pairMono (A:=A) D i k) * (T p:ℝ)^2
  small i := (hl i).root
  bump i k := (hl i).pair (is_pair (A:=A) D i k)

lemma keep_tracks (hl : FitsProducts A D L) : Tracks A (keep D hl) L := ⟨fun _ => rfl,fun _ _ => rfl⟩
lemma keep_fits (hl : FitsProducts A D L) : FitsProducts A (keep D hl) L := hl
lemma keep_clear (hl : FitsProducts A D L) (hD : D.Clear) : (keep D hl).Clear := hD

def Faithful (call : Call p C δ w t I f U) (R : Drawn A) :=
  let X := A.coefficients call R.R.inputs
  R.P = A.deckPoly X ∧ R.D.Clear ∧ FitsProducts A R.D X ∧ Tracks A R.D X

end LiftLaw
end DN
end FourTerm
