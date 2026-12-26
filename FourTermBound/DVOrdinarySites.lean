module

public import FourTermBound.DVCoordinateComparison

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


open MeasureTheory DL DL.Code Cover
open scoped ENNReal

def nearestAt (A : Chart p w U) (L : A.Coeff) (m : Mono A.total) (k : Fin d) :=
  nearest (centeredAt A L m k)

def errorAt (A : Chart p w U) (L : A.Coeff) (m : Mono A.total) :=
  centeredAt A L m - lift (nearestAt A L m)

variable (L : A.Coeff)

lemma centered_mon (s t : Var A.total) :
    centeredAt A L (mon s t) = A.entry L s t := by
  have hr : mon s t = mon none none ↔ s = none ∧ t = none := by
    constructor
    · intro he
      rcases mon_eq he with h|h <;> exact h
    rintro ⟨rfl,rfl⟩
    rfl
  funext k
  rw [centeredAt,Pi.sub_apply]
  simp only [hr,ite_apply,Pi.zero_apply,Chart.entry,ordinary]
  rcases mon_cases s t with he|he <;> rw [he]
  · simp only [DM.symmetric L t s,eq_comm (a:=t) (b:=s)]

lemma nearest_mon (s t : Var A.total) :
    nearestAt A L (mon s t) = A.beta L s t := by
  funext k
  rw [nearestAt,centered_mon]
  rfl

lemma error_mon (s t : Var A.total) :
    errorAt A L (mon s t) = A.residuals L s t := by
  funext k
  rw [errorAt,centered_mon,nearest_mon]
  rfl

lemma centered_inside (m : Mono A.total) : U.W.mem (centeredAt A L m) := by
  rw [← mon_restore m,centered_mon]
  intro i
  have ho := DM.inside L m.val.1 m.val.2 i
  have hb := A.center i
  simp only [rowValue] at ho hb ⊢
  simp only [Chart.entry,mul_sub,sum_sub_distrib]
  split_ifs <;> simp only [mul_zero,sum_const_zero,← mul_div_assoc,← Finset.sum_div,ho,hb] <;> ring

lemma centered_value (z : Pt A.total) (k : Fin d) :
    readR (atMono (A.homogeneous z)) (centeredAt A L) k =
      DM.readAt L.val (A.homogeneous z) k/2 - A.b k := by
  rw [readR_at,read_ordinary]
  simp only [centeredAt,Pi.sub_apply,mul_sub,sum_sub_distrib]
  congr 1
  rw [sum_eq_single (mon none none)]
  · simp [atMono,mon,Chart.homogeneous]
  · intro m _ he
    simp [he]
  simp

end LiftLaw
end DN
end FourTerm
