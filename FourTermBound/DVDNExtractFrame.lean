module

public import FourTermBound.DVDNSeed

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

namespace Spatial
variable (R : Spatial A)

lemma primary (i j : Fin I.n) :
    |mesh p I i * (R.X i (A.first j):ℝ) - (if i = j then tau (B p)/4 else 0)| ≤
        jitter (tau (B p)) I.n ∧
    |mesh p I i * (R.Y i (A.first j):ℝ)| ≤ jitter (tau (B p)) I.n := by
  have ht : j.val < I.n+32 := by omega
  have hm : j.val = i.val ↔ i = j := by rw [Fin.val_inj,eq_comm]
  have hx := R.hx i (some (A.first j))
  have hy := R.hy i (some (A.first j))
  simpa [mesh,Chart.pitch,Chart.location,Chart.half,Chart.noiseWidth,
    A.first_side,A.first_idx,ht,hm] using And.intro hx hy

lemma auxiliary (i : Fin I.n) (j : Fin 32) :
    |mesh p I i * (R.X i (A.extra j):ℝ)| ≤ jitter (tau (B p)) I.n ∧
    |mesh p I i * (R.Y i (A.extra j):ℝ)| ≤ jitter (tau (B p)) I.n := by
  have ht : I.n+j.val < I.n+32 := by omega
  have hm : I.n+j.val ≠ i.val := by omega
  have hx := R.hx i (some (A.extra j))
  have hy := R.hy i (some (A.extra j))
  simpa [mesh,Chart.pitch,Chart.location,Chart.half,Chart.noiseWidth,
    A.extra_side,A.extra_idx,ht,hm] using And.intro hx hy

def frame : Frame p I where
  x i := R.X i none
  z i := R.Y i none
  X i j := R.X i (A.first j)
  Y i j := R.Y i (A.first j)
  U i j := R.X i (A.extra j)
  V i j := R.Y i (A.extra j)
  hx := A.root R.hx
  hz := A.second R.hy
  regular := R.primary
  extra := R.auxiliary

def base : Pt I.n := fun i => R.X i none + R.Y i none
def col (i : Fin I.n) (j : Fin A.total) := R.X i j + R.Y i j
def lin : Pt A.total →+ Pt I.n where
  toFun z i := ∑ j, R.col i j*z j
  map_zero' := by funext i;simp
  map_add' x y := by funext i;simp [mul_add,sum_add_distrib]

def site (z : Pt A.total) := R.base + R.lin z

lemma other (i : Fin I.n) (j : Fin A.total) (hj : I.n+32 ≤ j.val) :
    |A.pitch i (some j) * (R.col i j:ℝ)| ≤ 2*(sigma p/(100*A.total)) := by
  have ht : ¬j.val < I.n+32 := not_lt.mpr hj
  have hm : j.val ≠ i.val := by omega
  have hx := R.hx i (some j)
  have hy := R.hy i (some j)
  simp [Chart.location,Chart.half,Chart.noiseWidth,ht,hm] at hx hy
  rw [← abs_mul] at hx hy
  rw [col,Int.cast_add,mul_add,two_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

end Spatial
end DN
end FourTerm
