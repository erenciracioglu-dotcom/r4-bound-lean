module

public import FourTermBound.DVDNOrder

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

/-- One of the two integer uniform summands of the spatial sample.
None denotes the root, some j denotes a column of V. -/
abbrev Seed (A : Chart p w U) := Fin I.n → Option (Fin A.total) → ℤ

namespace Chart
variable (A : Chart p w U)

def pitch (i : Fin I.n) : Option (Fin A.total) → ℝ
  | none => 1/I.H i
  | some j => (A.sides j:ℝ)/I.H i

def noiseWidth (j : Fin A.total) :=
  if j.val < I.n+32 then jitter (tau (B p)) I.n
  else sigma p/(100*A.total)

def half (firstDraw : Bool) : Option (Fin A.total) → ℝ
  | none => if firstDraw then 1/2-4*tau (B p) else tau (B p)
  | some j => A.noiseWidth j

def location (firstDraw : Bool) (i : Fin I.n) : Option (Fin A.total) → ℝ
  | none => if firstDraw then 1/2 else 0
  | some j => if firstDraw then (if j.val = i.val then tau (B p)/4 else 0) else 0

def supports (h : Bool) (X : Seed A) : Prop :=
  ∀ i j, |A.pitch i j * (X i j:ℝ) - A.location h i j| ≤ A.half h j

lemma pitch_pos (i : Fin I.n) (j : Option (Fin A.total)) : 0 < A.pitch i j := by
  have hh := I.pos i
  cases j with
  | none => rw [pitch];positivity
  | some j => rw [pitch];have := A.side_pos j;positivity

lemma root {X : Seed A} (h : A.supports true X) (i : Fin I.n) :
    4*tau (B p) ≤ (X i none:ℝ)/I.H i ∧ (X i none:ℝ)/I.H i ≤ 1-4*tau (B p) := by
  have hh := h i none
  simp only [pitch,one_div,inv_mul_eq_div,location,half,ite_true,abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

lemma second {X : Seed A} (h : A.supports false X) (i : Fin I.n) :
    |(X i none:ℝ)/I.H i| ≤ tau (B p) := by
  simpa [pitch,location,half,inv_mul_eq_div] using h i none

end Chart

structure Spatial (A : Chart p w U) where
  X : Seed A
  Y : Seed A
  hx : A.supports true X
  hy : A.supports false Y

end DN
end FourTerm
