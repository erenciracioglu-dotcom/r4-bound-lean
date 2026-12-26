module

public import FourTermBound.DVBlockWords
public import FourTermBound.DVAxisReading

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




variable {Z : Table I.n j}

def firstAt (A : Chart p w U) : Fin A.large.n → Fin A.total :=
  fun i => Fin.natAdd A.longs (Fin.castAdd A.small.n i)

def lastAt (A : Chart p w U) : Fin A.small.n → Fin A.total :=
  fun i => Fin.natAdd A.longs (Fin.natAdd A.large.n i)

def actualInput (A : Chart p w U) : Axis A → (Mono A.total → ℤ) :=
  Sum.elim (fun i => extendWord (firstAt A) (specified A.large.R i))
    (fun i => extendWord (lastAt A) (specified A.small.R i))

def actualResult (A : Chart p w U) (y : ActualTable A j) : Vectors A j :=
  Sum.elim (fun i => Series.poly (Series.pack A.large.R (Series.first y) i))
    (fun i => Series.poly (Series.pack A.small.R (Series.last y) i))

lemma actual_image (x : LongTable A j) (y : ActualTable A j) (i : Axis A) :
    (quadratics (combine x y)).mulVec (actualInput A i) = actualResult A y i := by
  cases i with
  | inl i =>
    have he : combine x y ∘ firstAt A = Series.first (n:=A.large.n) (n':=A.small.n) y := by
      funext k
      rw [Function.comp_apply,firstAt,combine]
      exact Fin.append_right _ _ _
    simp only [actualInput,actualResult,Sum.elim_inl,fixed_image,he]
  | inr i =>
    have he : combine x y ∘ lastAt A = Series.last (n:=A.large.n) (n':=A.small.n) y := by
      funext k
      rw [Function.comp_apply,lastAt,combine]
      exact Fin.append_right _ _ _
    simp only [actualInput,actualResult,Sum.elim_inr,fixed_image,he]

lemma literal_norm {l : ℕ} (v : Series.Batch j l) (z : Pos j → ℤ) {S : ℝ} (hs : 0 ≤ S) :
    ‖Series.literal S z v‖ =
      (if Series.poly v = z then S ^ Fintype.card (Pos j) else 0) := by
  unfold Series.literal
  split <;> simp [Complex.norm_real,abs_of_nonneg hs]

lemma actual_factor (A : Chart p w U) (z : Vectors A j) (y : ActualTable A j) :
    ‖outputAtoms A z y‖ = ∏ i, if actualResult A y i = z i then
      scale A i ^ Fintype.card (Pos j) else 0 := by
  simp only [outputAtoms,Series.joinedOutputs,norm_mul,Series.outputs,norm_prod,
    Fintype.prod_sum_type]
  congr 1
  · exact prod_congr rfl fun i _ => literal_norm _ _ (scale_nn A (.inl i))
  exact prod_congr rfl fun i _ => literal_norm _ _ (scale_nn A (.inr i))

end LiftLaw
end DN
end FourTerm
