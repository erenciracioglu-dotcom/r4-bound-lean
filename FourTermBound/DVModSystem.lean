module

public import FourTermBound.DVIntPolys
public import FourTermBound.DVFiniteLaw
public import FourTermBound.DVDet

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ

/-- L,P in DQ (1), evaluated in the parallel labels and two lists of actual
inputs. X,Z are the integer numerators of the extra label in DT §4. -/
structure System (j s n a d k : ℕ) where
  m : ℕ
  M : ℕ
  h : ℕ
  positive : 0 < M
  step : 0 < h
  divides : h ∣ M
  base : Pt m
  L : Fin j → Line (Args m s n)
  P : Fin a → Quadric (Args m s n)
  X : Fin d → Line (Args m s n)
  Z : Fin k → Quadric (Args m s n)

variable {j s n a d k : ℕ} (D : System j s n a d k)

namespace System

def inputs : Progressions D.m where
  step := D.h
  positive := D.step
  base := D.base
  len _ := D.M/D.h
  nonempty _ := Nat.div_pos (Nat.le_of_dvd D.positive D.divides) D.step

def site (r : Pt D.m) (u : Pt s) (v : Pt n) : Pt j :=
  fun i => (D.L i).eval (args r u v)

def output (r : Pt D.m) (u : Pt s) (v : Pt n) : Pt a :=
  fun i => (D.P i).eval (args r u v)

def horiz (r : Pt D.m) (u : Pt s) (v : Pt n) : Pt d :=
  fun i => (D.X i).eval (args r u v)

def central (r : Pt D.m) (u : Pt s) (v : Pt n) : Pt k :=
  fun i => (D.Z i).eval (args r u v)

def linearMinor (c : Fin j → Fin D.m) : Matrix (Fin j) (Fin j) ℤ :=
  Matrix.of fun i l => (D.L i).l (.inl (c l))

def minor {r : ℕ} (b : Pt a) (row col : Fin r → Fin D.m) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i l => ∑ t, b t * (D.P t).hessian (.inl (row i)) (.inl (col l))

/-- Rank over every prime dividing M, by unit minors. At two both cross terms count. -/
def Good (r : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ D.M →
    (∃ c : Fin j → Fin D.m, ¬ (p:ℤ) ∣ (D.linearMinor c).det) ∧
    (∀ b : Pt a, ¬ Matches p b 0 → ∃ row col : Fin r → Fin D.m,
      ¬ (p:ℤ) ∣ (D.minor b row col).det)

def conditional (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n) (F : Pt d → Pt k → ℝ) :=
  (D.M:ℝ)^(j+a) * avg D.inputs.support fun r =>
    if Matches D.M (D.site r u v) i ∧ Matches D.M (D.output r u v) b then
      F (D.horiz r u v) (D.central r u v) else 0

end System

/-- Integer form of the sections at the end of DQ §3. The adjustment
applies only to central outputs. Its entries may have arbitrary size. -/
structure Branch (D : System j s n a d k) where
  g : ℕ
  pos : 0 < g
  divisor : g ∣ D.M
  L : Fin D.m → Line (Args j s n)
  A : Fin k → Pt a

def TestMod (M : ℕ) (F : Pt d → Pt k → ℝ) : Prop :=
  (∀ x z, |F x z| ≤ 1) ∧
    ∀ x y z w, Matches M x y → Matches M z w → F x z = F y w

variable {D}

namespace Branch
variable (B : Branch D)

def sub (i : Pt j) (u : Pt s) (v : Pt n) : Pt D.m :=
  fun l => (B.L l).eval (args i u v)

def agree (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n) :=
  Matches D.h i (D.site D.base u v) ∧ Matches B.g (D.output (B.sub i u v) u v) b

def mass := (D.h:ℝ)^j * (B.g:ℝ)^a

def adjusted (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n) (F : Pt d → Pt k → ℝ) :=
  let r := B.sub i u v
  F (D.horiz r u v) (D.central r u v + linear B.A (b - D.output r u v))

def reweight (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n) (F : Pt d → Pt k → ℝ) :=
  if B.agree i b u v then B.mass * B.adjusted i b u v F else 0

end Branch

/-- The identity (4) = expectation of (5) and the matching first moment.
This definition does not involve the spatial test or the chosen orbit. -/
def Expansion (D : System j s n a d k) (x : ℝ) : Prop :=
  ∃ (α : Type) (Q : Rule α) (R : α → Branch D),
    Q.apply (fun z => (R z).mass * ((R z).g:ℝ)) ≤ exp (x^150) ∧
    ∀ i b u v F, TestMod D.M F →
      D.conditional i b u v F = Q.apply (fun z => (R z).reweight i b u v F)

end DQ
end FourTerm
