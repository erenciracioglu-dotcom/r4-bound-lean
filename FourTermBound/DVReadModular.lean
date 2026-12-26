module

public import FourTermBound.DVObservations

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


variable {R : Drawn A} {z : Pt A.total}

variable {r₀ : Pt A.longs} {u₀ : Pt A.small.n} {v₀ : Pt A.large.n}
namespace TracksAt
variable (h : TracksAt R (Fin.append r₀ (Fin.append v₀ u₀)))
include h

lemma integer_output (i : Fin A.a) :
    (R.P i).eval (DQ.args r₀ u₀ v₀) =
      readHeight A (A.deck i) (R.R.site (Fin.append r₀ (Fin.append v₀ u₀))) := by
  have e : Fin.append r₀ (Fin.append v₀ u₀) ∘ A.number = DQ.args r₀ u₀ v₀ :=
    funext (reindex_apply r₀ u₀ v₀)
  exact (congrArg (R.P i).eval e.symm).trans (h.deck i)

theorem modular_output (Z : Window A) (W : Right Z) (hg : R.Good) :
    let D := (R.modular Z W hg).D
    let x := D.site r₀ u₀ v₀
    (∀ i, D.output r₀ u₀ v₀ i = readHeight A (A.deck i) x) ∧
    (∀ i, readHeight A (A.O i) x = 0) ∧
    (∀ i, sheetAt A (.inl i) x = A.large.R.products v₀ i) ∧
    (∀ i, sheetAt A (.inr i) x = A.small.R.products u₀ i) := by
  dsimp only
  rw [R.site Z W hg,R.output Z W hg]
  refine ⟨h.integer_output,h.omitZero,?_,?_⟩
  · have e : Fin.append r₀ (Fin.append v₀ u₀) ∘ firstAt A = v₀ := by
      funext i
      exact (Fin.append_right r₀ (Fin.append v₀ u₀) (Fin.castAdd A.small.n i)).trans
        (Fin.append_left v₀ u₀ i)
    exact fun i => (h.left i).trans (congrArg (fun z => A.large.R.products z i) e)
  · have e : Fin.append r₀ (Fin.append v₀ u₀) ∘ lastAt A = u₀ := by
      funext i
      exact (Fin.append_right r₀ (Fin.append v₀ u₀) (Fin.natAdd A.large.n i)).trans
        (Fin.append_right v₀ u₀ i)
    exact fun i => (h.right i).trans (congrArg (fun z => A.small.R.products z i) e)

end TracksAt
end LiftLaw
end DN
end FourTerm
