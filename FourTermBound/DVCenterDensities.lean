module

public import FourTermBound.DVLocalSampler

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

def densities (call : Call p C δ w t I f U) (hc : H.Columns) (hd : H.Rows)
    (hu : A.AllUpper) (ha : H.Aligned) : Densities p w U where
  ν := J.axes.centerLaw A.center J.M
  prob := J.axes.center_prob A.center J.M
  reference := A
  atlas := H.localChart call hd hu
  at_center _ := rfl
  common _ := rfl
  lift := H.atCenter call hc hd hu ha
  average := J.axes.averaged A.center J.M (H.sampler call hc hd).density
  integral L := by
    change Expected _ (fun y : Center U => (H.atCenter call hc hd hu ha y).density L) _
    simp_rw [H.density_shift call hc hd hu ha]
    exact J.axes.average_eq A.center J.M (H.sampler call hc hd).regular L
  constant := J.axes.averaged_constant A.center (H.sampler call hc hd).regular
    (X:=J.X) (wt:=J.weight) (H.sampler_formula call hc hd) J.det (input_cont J)
  mass := J.axes.average_mass A.center J.M (H.sampler call hc hd).regular
    (H.sampler call hc hd).total

theorem center_mean :
    ((H.densities call hc hd hu ha).family call).Compares call :=
  (H.densities call hc hd hu ha).compares call

theorem local_works (hD : J.D.Clear) (hR : Returns ((H.atCenter call hc hd hu ha y).law call)) :
    ((H.densities call hc hd hu ha).family call).Works call y :=
  (H.densities call hc hd hu ha).works call y (H.local_mixed call hc hd hu ha y hD) hR

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
