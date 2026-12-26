module

public import FourTermBound.DVChangeChart
public import FourTermBound.DVMixedSampler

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

variable (hu : A.AllUpper) (y : Center U)

def Aligned : Prop :=
  ∀ i z, mat A.row z (H.large.loc i) = DN.coordinate (chartWidth (B p) w)
    (A.deck (H.large.loc i)) (H.large.size i) z

include hd

lemma all_rows (i : Sheets A β) :
    ProjectionRow U (H.large.rowsFor i) (H.digitScale i) (chartWidth (B p) w) (B p) := by
  rw [← H.sheets]
  exact ⟨hd.zero i,hd.size i⟩

include hu in
lemma change_ok : A.Change where
  upper := hu
  left i := H.all_rows hd (.inr (.inr (.inl i)))
  right i := H.all_rows hd (.inr (.inr (.inr i)))
  missing i := H.all_rows hd (.inr (.inl i))

def kindsAt (call : Call p C δ w t I f U) (hd : H.Rows) (hu : A.AllUpper)
    (ha : H.Aligned) (y : Center U) : Kinds (A.atCenter call (H.change_ok hd hu) y) where
  kind := J.G.kind
  size := J.G.size
  coordinate i Y hy z _ _ := by
    change J.G.kind i = some Y at hy
    obtain ⟨r,rfl⟩ := H.equiv.surjective i
    rcases r with r|r
    · rw [Sum.elim_inl,H.continuous] at hy
      contradiction
    rw [Sum.elim_inr,H.discrete,Option.some.injEq] at hy
    subst Y
    change mat A.row (normalizedError (A.atCenter call (H.change_ok hd hu) y) z)
      (H.large.loc r) = _
    rw [ha]
    have he := (H.all_rows hd (.inl r)).exact_at call (chart_bounds A.big call.width).1 y z
    have hv : Grid.value (chartPolys U (idCut I) y.val) z =
        fun i => (U.C i).eval z - y.val i := by
      funext i
      simp only [Grid.value,chartPolys,Quad.minus_eval,Quad.pull_eval,idCut_at]
    rw [hv] at he
    exact he

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
