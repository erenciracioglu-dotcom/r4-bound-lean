module

public import FourTermBound.DVLocalCoordinates
public import FourTermBound.DVDensityLaw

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

variable (hu : A.AllUpper) (ha : H.Aligned) (y : Center U)

def atCenter (call : Call p C δ w t I f U) (hc : H.Columns) (hd : H.Rows)
    (hu : A.AllUpper) (ha : H.Aligned) (y : Center U) :
    LiftLaw (H.localChart call hd hu y) :=
  (H.localData call hd hu ha y).sampler call (H.local_columns call hc hd hu ha y)
    (H.local_rows call hd hu ha y)

include hc

lemma local_formula (L : A.Coeff) :
    ENNReal.ofReal ((H.atCenter call hc hd hu ha y).density L) =
      (H.localLaw call hd hu ha y).input L :=
  (H.localData call hd hu ha y).sampler_formula call (H.local_columns call hc hd hu ha y)
    (H.local_rows call hd hu ha y) L

theorem density_shift (L : A.Coeff) :
    (H.atCenter call hc hd hu ha y).density L =
    (H.sampler call hc hd).density (L+J.axes.change A.total A.b y) := by
  have he := H.local_formula call hc hd hu ha y L
  rw [H.local_input call hd hu ha y L,← H.sampler_formula call hc hd _] at he
  have ht := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (((H.atCenter call hc hd hu ha y).regular.cap L).1),
    ENNReal.toReal_ofReal (((H.sampler call hc hd).regular.cap _).1)] at ht
  exact ht

theorem local_mixed (hD : J.D.Clear) :
    (H.atCenter call hc hd hu ha y).Mixed call :=
  (H.localData call hd hu ha y).sampler_mixed call (H.local_columns call hc hd hu ha y)
    (H.local_rows call hd hu ha y) hD

theorem local_comparison (hb : B p ≤ b) (hE : b^100 ≤ E p) (hμ : exp (-(b^6)) ≤ A.μ) :
    (H.atCenter call hc hd hu ha y).Comparison call b :=
  (H.localData call hd hu ha y).sampler_comparison call (H.local_columns call hc hd hu ha y)
    (H.local_rows call hd hu ha y) hb hE hμ

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
