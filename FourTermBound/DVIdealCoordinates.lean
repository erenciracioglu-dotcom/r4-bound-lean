module

public import FourTermBound.DVScanSite
public import FourTermBound.DVReadModular
public import FourTermBound.DVIdealMoves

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

open MeasureTheory CX
variable {q : ℕ}

open DS

namespace LiftLaw
open CoeffRow Segment
variable (R : Drawn A) (s : Pt A.longs) (u : Pt A.small.n) (v : Pt A.large.n)

def leading (A : Chart p w U) (t : Vec A.longs) : Vec I.n :=
  fun i => t (Fin.castAdd (rest p A.a) (Fin.castAdd 32 i))
def middle (A : Chart p w U) (t : Vec A.longs) : Vec 32 :=
  fun i => t (Fin.castAdd (rest p A.a) (Fin.natAdd I.n i))
def last (A : Chart p w U) (t : Vec A.longs) : Vec (rest p A.a) :=
  fun i => t (Fin.natAdd (I.n+32) i)
def Ystar (t : Vec A.longs) : Vec I.n := R.R.frame.atReal (leading A t) (middle A t)
def Pstar (t : Vec A.longs) : Vec A.a := R.D.out (last A t)
def actualSheet (A : Chart p w U) (u : Pt A.small.n) (v : Pt A.large.n) : Axis A → ℤ :=
  Sum.elim (A.large.R.products v) (A.small.R.products u)
def paramSite (A : Chart p w U) (s : Pt A.longs) (u : Pt A.small.n) (v : Pt A.large.n) :=
  Fin.append s (Fin.append v u)

lemma Ystar_cont : Continuous (Ystar R) := by
  apply continuous_pi
  intro i
  unfold Ystar leading middle Frame.atReal Matrix.mulVec dotProduct
  fun_prop

lemma Pstar_cont : Continuous (Pstar R) := by
  unfold Pstar last Products.out
  fun_prop

lemma Ystar_time :
    Ystar R (atTime p s) = R.R.frame.atReal
      (Spatial.label A (paramSite A s u v) ∘ A.first)
      (Spatial.label A (paramSite A s u v) ∘ A.extra) := by
  have h₁ : Spatial.label A (paramSite A s u v) ∘ A.first = leading A (atTime p s) := by
    funext i
    simp only [Function.comp_apply,Spatial.label,A.first_side]
    simp only [Chart.first,paramSite]
    exact congrArg (fun k : ℤ => (k:ℝ)/T p) (Fin.append_left s (Fin.append v u) (Fin.castAdd (rest p A.a) (Fin.castAdd 32 i)))
  have h₂ : Spatial.label A (paramSite A s u v) ∘ A.extra = middle A (atTime p s) := by
    funext i
    simp only [Function.comp_apply,Spatial.label,A.extra_side]
    simp only [Chart.extra,paramSite]
    exact congrArg (fun k : ℤ => (k:ℝ)/T p) (Fin.append_left s (Fin.append v u) (Fin.castAdd (rest p A.a) (Fin.natAdd I.n i)))
  rw [h₁,h₂]
  rfl

lemma Pstar_time : Pstar R (atTime p s) = R.D.out (theta A (paramSite A s u v)) := by
  have h : theta A (paramSite A s u v) = last A (atTime p s) := by
    funext i
    simp only [theta,Chart.paired,paramSite]
    exact congrArg (fun k : ℤ => (k:ℝ)/T p) (Fin.append_left s (Fin.append v u) (Fin.natAdd (I.n+32) i))
  rw [h]
  rfl

lemma TracksAt.actual {R : Drawn A} {s : Pt A.longs} {u : Pt A.small.n} {v : Pt A.large.n}
    (h : TracksAt R (paramSite A s u v)) (i) :
    readHeight A (dual A i) (R.R.site (paramSite A s u v)) = actualSheet A u v i := by
  rcases i with i|i
  · have e : paramSite A s u v ∘ firstAt A = v := by
      funext i
      exact (Fin.append_right s (Fin.append v u) (Fin.castAdd A.small.n i)).trans
        (Fin.append_left v u i)
    exact (h.left i).trans (congrArg (fun z => A.large.R.products z i) e)
  have e : paramSite A s u v ∘ lastAt A = u := by
    funext i
    exact (Fin.append_right s (Fin.append v u) (Fin.natAdd A.large.n i)).trans
      (Fin.append_right v u i)
  exact (h.right i).trans (congrArg (fun z => A.small.R.products z i) e)

end LiftLaw
end DN
end FourTerm
