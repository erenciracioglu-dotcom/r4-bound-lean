module

public import FourTermBound.DVXTwoRecover

@[expose] public section

/-!
# The central term of the recovery in two blocks of variables, in stacked form

Written by Claude (step C5 for `SampleContacts`; DS section 3: "the central
terms that are at most linear in v have coefficients affine in z for each v
slope"). The central term `twoLower` of `recover_two` is, in each
coordinate, its value at kept variables zero plus a sum over the kept
variables `v j` of a slope, and each slope is a constant `baseSlope` plus a
sum over the frozen variables `z t` of constants `crossSlope`. These
`m * (1 + m')` constant vectors are what the stacked insertion of DS
section 3 carries.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.Groups DI.Sample

variable {m m' d k : ℕ}

/-- The difference of the central parts of the two orbits of `recover_two`,
in one coordinate. -/
def gapCentral (G : Law d k) (g h : Orbit (m + m') d k) (i : Fin k)
    (x : Pt (m + m')) : ℝ :=
  g.Z x i - (DH.product G (gapOrbit g h) h).Z x i

lemma gapCentral_quadratic (G : Law d k) (g h : Orbit (m + m') d k) (i : Fin k) :
    Quadratic (gapCentral G g h i) := by
  have h1 := (g.quad i).add (((DH.product G (gapOrbit g h) h).quad i).mul_left (-1))
  have e : gapCentral G g h i =
      fun x => g.Z x i + (-1) * (DH.product G (gapOrbit g h) h).Z x i := by
    funext x
    simp only [gapCentral]
    ring
  rw [e]
  exact h1

lemma twoLower_eq (G : Law d k) (g h : Orbit (m + m') d k) (v : Pt m) (z : Pt m')
    (i : Fin k) :
    twoLower G g h v z i =
      oddPart (gapCentral G g h i) v z + gapCentral G g h i (Fin.append 0 z) := by
  simp only [twoLower,gapCentral,oddPart]
  ring

/-- The slope of the central term in the kept variable `j`, at frozen
variables zero. -/
def baseSlope (G : Law d k) (g h : Orbit (m + m') d k) (j : Fin m) : Vec k :=
  fun i => oddPart (gapCentral G g h i) (axis j) 0

/-- The change of the slope in the kept variable `j` for one step of the
frozen variable `t`. -/
def crossSlope (G : Law d k) (g h : Orbit (m + m') d k) (j : Fin m) (t : Fin m') :
    Vec k :=
  fun i => oddPart (gapCentral G g h i) (axis j) (axis t) -
    oddPart (gapCentral G g h i) (axis j) 0

/-- The central term in stacked form. -/
theorem twoLower_stack (G : Law d k) (g h : Orbit (m + m') d k) (v : Pt m)
    (z : Pt m') (i : Fin k) :
    twoLower G g h v z i = twoLower G g h 0 z i +
      ∑ j, (v j : ℝ) * (baseSlope G g h j i +
        ∑ t, (z t : ℝ) * crossSlope G g h j t i) := by
  rw [twoLower_eq,twoLower_eq,oddPart_zero,zero_add,
    oddPart_stack (gapCentral_quadratic G g h i) v z]
  simp only [baseSlope,crossSlope]
  ring

end DX
end FourTerm
