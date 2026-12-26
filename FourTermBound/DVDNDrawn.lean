module

public import FourTermBound.DVDNModulus
public import FourTermBound.DVDNLabels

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

abbrev Labels (A : Chart p w U) := DQ.Args A.longs A.small.n A.large.n

/-- The spatial draw, the integer deck polynomials, and the retained
constant and paired coefficients defining the DR output. -/
structure Drawn (A : Chart p w U) where
  R : Spatial A
  P : Fin A.a → DQ.Quadric (Labels A)
  D : Products p A.a (DS.rest p A.a)

/-- Common denominator and raw numerator polynomials, after fixing
the group. -/
structure Right (Z : Window A) where
  q : ℕ
  pos : 0 < q
  cap : (q:ℝ) ≤ DS.leftPrice p w
  X : Fin Z.item.d → DQ.Line (Labels A)
  Y : Fin Z.item.k → DQ.Quadric (Labels A)

namespace Drawn
variable (L : Drawn A)

/-- Both rank tests are independent of the DI slice and group. -/
def raw : DQ.System I.n A.small.n A.large.n A.a 0 0 where
  m := A.longs
  M := cover p w
  h := 1
  positive := cover_pos _ _
  step := by decide
  divides := one_dvd _
  base := 0
  L := L.R.line
  P := L.P
  X i := Fin.elim0 i
  Z i := Fin.elim0 i

def Good : Prop := L.raw.Good (rank p)

def model (Z : Window A) : DS.Model Z.outputs := ⟨L.R.frame,L.D⟩

variable (Z : Window A) (H : Right Z)

def system : DQ.System I.n A.small.n A.large.n A.a Z.item.d Z.item.k where
  m := A.longs
  M := cover p w
  h := Z.V.step
  positive := cover_pos _ _
  step := Z.V.positive
  divides := step_dvd Z
  base j := Z.V.base (Fin.castAdd A.actual j)
  L := L.R.line
  P := L.P
  X := H.X
  Z := H.Y

def modular (hg : L.Good) : Modular Z.outputs where
  D := L.system Z H
  step := rfl
  labels := A.vars_eq
  good := hg
  q := H.q
  pos := H.pos
  depth := right_dvd A.big H.pos H.cap

theorem site (hg : L.Good) (r : Pt A.longs) (u : Pt A.small.n) (v : Pt A.large.n) :
    (L.modular Z H hg).D.site r u v = L.R.site (Fin.append r (Fin.append v u)) :=
  funext (L.R.eval r u v)

theorem output (hg : L.Good) (r : Pt A.longs) (u : Pt A.small.n) (v : Pt A.large.n) :
    (L.modular Z H hg).D.output r u v = fun i => (L.P i).eval (DQ.args r u v) :=
  rfl

end Drawn
end DN
end FourTerm
