module

public import FourTermBound.DVDNAxis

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

/-- One set of actual axes and the corresponding integer parameter
blocks. No physical slice or group test has been fixed yet. -/
structure Sheets (p : ℕ) (w : ℝ) {I : Box} {d : ℕ} (U : Fiber I d) (b : Vec d) where
  a : ℕ
  n : ℕ
  R : Blocks n a (pairs p)
  N : Vec a
  H : Fin a → Pt d
  e : Fin a → Vec d → ℝ
  size : ∀ i, exp (5*B p) ≤ N i
  limit : ∀ i, N i^2 ≤ (T p:ℝ)^1000
  origin : R.offset = 0
  coord : Coordinates I (chartPolys U (idCut I) b) H (DJ.squares N) e (chartWidth (B p) w)
  lip : ∀ i, Lip (e i) (dtLip (B p))

/-- Projected chart for the site estimates of DT and the real and
integer tests of DR. Its center is chosen before the DI list index
and before the slice. -/
structure Chart (p : ℕ) (w : ℝ) {I : Box} {d : ℕ} (U : Fiber I d) where
  big : 100 ≤ B p
  b : Vec d
  center : U.W.mem b
  μ : ℝ
  large : Sheets p w U b
  small : Sheets p w U b
  above : ∀ i, exp (B p^100000) < large.N i^2
  below : ∀ i, small.N i^2 ≤ exp (B p^100000)
  a : ℕ
  o : ℕ
  dims : a+o+large.a+small.a = d
  row : Fin a → Vec d
  deck : Fin a → Pt d
  O : Fin o → Pt d
  e : Fin o → Vec d → ℝ
  N : Vec o
  norm : ∀ i, Lip (fun z => mat row z i) (exp (B p^10))
  omitted : ∀ i, 0 < N i ∧ N i ≤ exp (10*B p)
  loc : Coordinates I (chartPolys U (idCut I) b) O N e (chartWidth (B p) w)
  lip : ∀ i, Lip (e i) (exp (B p^10))
  col : Fin a → Vec d
  bounded : ∀ j, Bounded (col j) 2
  inverse : ∀ i j, mat row (col i) j = if i = j then 1 else 0
  lifts : ∀ i, DL.Lifts U.W (chartWidth (B p) w) (exp (3*E p)) (col i)
  mass : exp (-P p/2) ≤ μ
  upper : avg I.sites (fun i => indicator
    (block (value (chartPolys U (idCut I) b) i) (chartWidth (B p) w))) ≤ μ*exp (B p^5)

namespace Chart
variable (A : Chart p w U)

def longs := I.n+32+DS.rest p A.a
def actual := A.large.n + A.small.n
def total := A.longs + A.actual

lemma outputs : A.a ≤ d := by have := A.dims;omega
lemma count : A.large.a + A.small.a ≤ d := by have := A.dims;omega

lemma inputs : A.actual ≤ d*(2*pairs p+1) := by
  rw [actual,← A.large.R.size,← A.small.R.size,← add_mul]
  exact Nat.mul_le_mul_right _ A.count

lemma vars_eq : A.total = vars p I.n A.a A.actual := by
  rw [total,longs,vars,DS.rest]
  omega

end Chart
end DN
end FourTerm
