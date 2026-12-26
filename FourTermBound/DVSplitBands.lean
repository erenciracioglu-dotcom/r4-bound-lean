module

public import FourTermBound.DVIdealCoordinates
public import FourTermBound.DVTimeSplit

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

variable (S : Segment A b) (x : Vec (I.n+32)) (r₀ : Vec (rest p A.a))

def atFirst (x : Vec (I.n+32)) :=
  (S.plane R).image (fun i => x (Fin.castAdd 32 i)) (fun i => x (Fin.natAdd I.n i))

lemma first_cont : Continuous (atFirst R S) := by
  apply continuous_pi
  intro i
  simp only [atFirst,Plane.image,Plane.root,mat,Pi.add_apply,Matrix.mulVec,dotProduct]
  fun_prop

lemma at_append (x : Vec I.n) (e : Vec 32) :
    atFirst R S (Fin.append x e) = (S.plane R).image x e := by
  simp only [atFirst,Fin.append_left,Fin.append_right]

lemma leading_append :
    leading A (S.bands.param (Fin.append x r₀)) =
      S.primary.param (fun i => x (Fin.castAdd 32 i)) := by
  funext i
  simp only [leading,Band.param,Fin.append_left]
  rfl

lemma middle_append :
    middle A (S.bands.param (Fin.append x r₀)) =
      S.extra.param (fun i => x (Fin.natAdd I.n i)) := by
  funext i
  simp only [middle,Band.param,Fin.append_left]
  rfl

lemma last_append :
    last A (S.bands.param (Fin.append x r₀)) = S.paired.param r₀ := by
  funext i
  simp only [last,Band.param,Fin.append_right]
  rfl

lemma position_append :
    Ystar R (S.bands.param (Fin.append x r₀)) = atFirst R S x := by
  rw [Ystar,leading_append,middle_append,atFirst,plane,R.R.frame.mapped]

lemma real_append :
    Pstar R (S.bands.param (Fin.append x r₀)) = R.D.out (S.paired.param r₀) := by
  rw [Pstar,last_append]

end LiftLaw
end DN
end FourTerm
