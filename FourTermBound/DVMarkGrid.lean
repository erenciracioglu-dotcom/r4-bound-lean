module

public import FourTermBound.DVClosest
public import FourTermBound.DVStableMiddle
public import FourTermBound.DVSliceGroups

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


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A)

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

open Menu DQ

variable (Y : Finset (SiteMaps Z)) {H : ℝ}
  (z z' : Mark A)



open Stretch
namespace Mark



variable (r : Pt A.longs)
def swapped := Fin.append r (Fin.append z.v z.u)

lemma swapped_mem (hz : inside z J) (hr : r ∈ J.indices.support) :
    swapped z r ∈ J.V.support :=
  (Groups.append_mem J.V r (Fin.append z.v z.u)).mpr
    ⟨hr,(Groups.append_mem (Groups.tail (n:=A.longs) (m:=A.actual) J.V) z.v z.u).mpr
      ⟨hz.1.2.1,hz.1.1⟩⟩

lemma swapped_u : (atSample A (swapped z r)).u = z.u := by
  funext i
  exact (Fin.append_right r (Fin.append z.v z.u) (Fin.natAdd A.large.n i)).trans
    (Fin.append_right z.v z.u i)

lemma swapped_v : (atSample A (swapped z r)).v = z.v := by
  funext i
  exact (Fin.append_right r (Fin.append z.v z.u) (Fin.castAdd A.small.n i)).trans
    (Fin.append_left z.v z.u i)

lemma swapped_t : (atSample A (swapped z r)).time = atTime p r := by
  funext i
  revert i
  rw [time,joined]
  apply (all_three (fun i x => x = (r i:ℝ)/T p) _ _ _).mpr
  have hh (i : Fin A.longs) := congrArg (fun k : ℤ => (k:ℝ)/T p)
    (Fin.append_left r (Fin.append z.v z.u) i)
  exact ⟨fun i => hh (Fin.castAdd (rest p A.a) (Fin.castAdd 32 i)),
    fun i => hh (Fin.castAdd (rest p A.a) (Fin.natAdd I.n i)),
    fun i => hh (Fin.natAdd (I.n+32) i)⟩

lemma select_raw (hz : inside z J) :
    ∃ r ∈ J.indices.support, ∀ i, |z.time i - atTime p r i| ≤ J.V.step/(T p:ℝ) := by
  have hh := J.in_cells.mp hz.2
  choose r hr he using fun i => cell_sample (hh i)
  refine ⟨r,(J.indices.mem_support _).mpr hr,?_⟩
  intro i
  rw [le_div_iff₀ (time_pos p),← abs_of_pos (time_pos p),← abs_mul,
    sub_mul,atTime,div_mul_cancel₀ _ (time_pos p).ne']
  exact he i

end Mark

end Segment
end DN
end FourTerm
