module

public import FourTermBound.DVXTwoBlock

@[expose] public section

/-!
# Recovery of an orbit in kept and frozen variables from its principal parts in the kept ones

Written by Claude (step C5 for `SampleContacts`; DS section 3, first two
paragraphs). Astra's `DH.restore` says that two orbits with the same value
at zero and the same principal parts (modulo a central subgroup) differ by
an affine central term. Here the orbits have two blocks of variables, the
kept ones `v` and the frozen ones `z`, and the principal parts are only
known to agree in `v`, for each fixed `z`. Then the horizontal parts differ
by a term `a z` that does not depend on `v` (`gapOrbit`), and after
multiplying by it on the left the central parts differ, modulo the
subgroup, by `twoLower`, which for each `z` is affine in `v`; by
`DVXTwoBlock` its slopes in `v` are affine in `z`.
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

variable {n m m' d k : ℕ} {H₀ : AddSubgroup (Vec k)}

/-- `DH.restore` with its central term written out, at one point. -/
lemma restore_at (g h : Orbit n d k) (h₀ : g.X 0 = h.X 0)
    (hs : ∀ y, Signal.ModCenter H₀ (DH.principal g y) (DH.principal h y)) (y : Pt n) :
    Signal.ModCenter H₀ (DH.pointAt g y)
      (DH.bump (DH.pointAt h y) (DH.lower g y - DH.lower h y)) := by
  refine ⟨?_,?_⟩
  · have hx : g.X y-g.X 0 = h.X y-h.X 0 := (hs y).1
    rw [h₀] at hx
    exact sub_left_inj.mp hx
  · change h.Z y+(DH.lower g y-DH.lower h y)-g.Z y ∈ H₀
    rw [show h.Z y+(DH.lower g y-DH.lower h y)-g.Z y =
      (DH.principal h y).2-(DH.principal g y).2 by unfold DH.lower; abel]
    exact (hs y).2

lemma tail_affine (i : Fin (m + m')) :
    Affine (fun x : Pt (m + m') =>
      ((Fin.append (0 : Pt m) (fun t => x (Fin.natAdd m t)) i : ℤ) : ℝ)) := by
  cases i using Fin.addCases with
  | left t => simpa only [Fin.append_left] using
      Affine.const (n:=m + m') (((0 : Pt m) t : ℤ) : ℝ)
  | right t => simpa only [Fin.append_right] using Affine.coord (Fin.natAdd m t)

/-- The horizontal gap between two orbits at the points with kept variables
zero, as an orbit that depends only on the frozen variables. -/
def gapOrbit (g h : Orbit (m + m') d k) : Orbit (m + m') d k where
  X x := g.X (Fin.append 0 (fun t => x (Fin.natAdd m t))) -
    h.X (Fin.append 0 (fun t => x (Fin.natAdd m t)))
  Z _ := 0
  aff j := ((g.aff j).substitute tail_affine).sub ((h.aff j).substitute tail_affine)
  quad _ := Quadratic.const _

lemma gap_at (g h : Orbit (m + m') d k) (y : Pt m) (z : Pt m') :
    (gapOrbit g h).X (Fin.append y z) =
      g.X (Fin.append 0 z) - h.X (Fin.append 0 z) := by
  simp only [gapOrbit,Fin.append_right]

/-- The central term of the recovery in two blocks of variables. -/
def twoLower (G : Law d k) (g h : Orbit (m + m') d k) (v : Pt m) (z : Pt m') : Vec k :=
  fun i => (oddPart (fun x => g.Z x i) v z -
      oddPart (fun x => (DH.product G (gapOrbit g h) h).Z x i) v z) +
    (g.Z (Fin.append 0 z) i - (DH.product G (gapOrbit g h) h).Z (Fin.append 0 z) i)

/-- Two orbits in kept and frozen variables whose principal parts in the
kept variables agree modulo a central subgroup, for every value of the
frozen ones: the first is, modulo the subgroup, the second multiplied on
the left by the horizontal gap and corrected by the central term
`twoLower`. -/
theorem recover_two (G : Law d k) (g h : Orbit (m + m') d k)
    (hs : ∀ z y, Signal.ModCenter H₀ (DH.principal (slice g z) y)
      (DH.principal (slice h z) y)) (v : Pt m) (z : Pt m') :
    Signal.ModCenter H₀ (DH.pointAt g (Fin.append v z))
      (DH.bump (DH.pointAt (DH.product G (gapOrbit g h) h) (Fin.append v z))
        (twoLower G g h v z)) := by
  have h₀ : (slice g z).X 0 = (slice (DH.product G (gapOrbit g h) h) z).X 0 := by
    show g.X (Fin.append 0 z) =
      (gapOrbit g h).X (Fin.append 0 z) + h.X (Fin.append 0 z)
    rw [gap_at]
    abel
  have hp (y : Pt m) : DH.principal (slice (gapOrbit g h) z) y = 0 := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · show (gapOrbit g h).X (Fin.append y z) - (gapOrbit g h).X (Fin.append 0 z) = 0
      rw [gap_at,gap_at,sub_self]
    · exact DH.high.affine (Affine.const 0) y
  have hq (y : Pt m) : Signal.ModCenter H₀ (DH.principal (slice g z) y)
      (DH.principal (slice (DH.product G (gapOrbit g h) h) z) y) := by
    have e : DH.principal (slice (DH.product G (gapOrbit g h) h) z) y =
        G.prod (DH.principal (slice (gapOrbit g h) z) y) (DH.principal (slice h z) y) :=
      DH.principal.product (slice (gapOrbit g h) z) (slice h z) G y
    rw [e,hp,Signal.start_zero]
    exact hs z y
  have hr := restore_at (slice g z) (slice (DH.product G (gapOrbit g h) h) z) h₀ hq v
  have e2 : DH.lower (slice g z) v - DH.lower (slice (DH.product G (gapOrbit g h) h) z) v =
      twoLower G g h v z := by
    funext i
    show DH.lower (slice g z) v i - DH.lower (slice (DH.product G (gapOrbit g h) h) z) v i =
      twoLower G g h v z i
    rw [lower_slice,lower_slice]
    unfold twoLower
    ring
  rw [e2] at hr
  exact hr

end DX
end FourTerm
