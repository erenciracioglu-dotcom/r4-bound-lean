module

public import FourTermBound.DVOneInput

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

variable (A : Chart p w U) (a₀ : Fin (rank p)) (b₀ : Fin (width p))

def smallPair (call : Call p C δ w t I f U) (A : Chart p w U)
    (a₀ : Fin (rank p)) (b₀ : Fin (width p)) : Mono A.longs :=
  mon (some (A.near (free_bounds call).1 a₀)) (some (A.far b₀))

def crossPair (call : Call p C δ w t I f U) (A : Chart p w U)
    (a₀ : Fin (rank p)) (b₀ : Fin (width p)) : Mono A.total :=
  mon (some (keepLong A (A.near (free_bounds call).1 a₀))) (some (keepLong A (A.far b₀)))

lemma cross_rename :
    renamed (keepLong A) (smallPair call A a₀ b₀) = crossPair call A a₀ b₀ := by
  rw [renamed,smallPair,crossPair]
  rcases mon_cases (some (A.near (free_bounds call).1 a₀)) (some (A.far b₀)) with he|he
  · rw [he]; rfl
  rw [he,mon_sym]
  rfl

lemma cross_inj {a₁ : Fin (rank p)} {b₁ : Fin (width p)}
    (he : crossPair call A a₀ b₀ = crossPair call A a₁ b₁) :
    a₀ = a₁ ∧ b₀ = b₁ := by
  rcases mon_eq he with ⟨ha,hb⟩|⟨ha,_⟩
  · have hi := congrArg Fin.val (keep_inj A (Option.some.inj ha))
    have hj := congrArg Fin.val (keep_inj A (Option.some.inj hb))
    rw [Chart.near_index,Chart.near_index] at hi
    rw [Chart.far_index,Chart.far_index] at hj
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  have hv := A.separated (free_bounds call).1 a₀ b₁
  rw [keep_inj A (Option.some.inj ha)] at hv
  exact False.elim (lt_irrefl _ hv)

lemma mixed_cross (q : ℕ) (L : A.Coeff) (i : Fin A.a) :
    A.mixedTable call q L i a₀ b₀ =
      (readRow (A.deck i) (nearestAt A L (crossPair call A a₀ b₀)) : ZMod q) := by
  have he : A.number (.inl (A.near (free_bounds call).1 a₀)) < A.number (.inl (A.far b₀)) :=
    A.separated (free_bounds call).1 a₀ b₀
  rw [Chart.mixedTable,DQ.Quadric.hessian,Chart.deckPoly]
  simp only [ite_eq_left he.le,ite_eq_right (not_le.mpr he),add_zero]
  rw [crossPair,nearest_mon]
  rfl

end LiftLaw
end DN
end FourTerm
