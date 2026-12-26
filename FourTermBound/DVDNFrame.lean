module

public import FourTermBound.DVDNLong
public import FourTermBound.DVReturn

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

attribute [local irreducible] K E B P T
variable {p : ℕ} {I : Box}

variable {q : ℕ}

open Grid DT DS

/-- The two integer draws of the root and of every kernel entry.
The remaining spatial columns are omitted in DR's real comparison. -/
structure Frame (p : ℕ) (I : Box) where
  x : Pt I.n
  z : Pt I.n
  X : Draw I.n
  Y : Draw I.n
  U : Fin I.n → Pt 32
  V : Fin I.n → Pt 32
  hx : ∀ i, 4*tau (B p) ≤ (x i:ℝ)/I.H i ∧ (x i:ℝ)/I.H i ≤ 1-4*tau (B p)
  hz : ∀ i, |(z i:ℝ)/I.H i| ≤ tau (B p)
  regular : Admissible (tau (B p)) (mesh p I) X Y
  extra : ∀ i j, |mesh p I i * (U i j:ℝ)| ≤ jitter (tau (B p)) I.n ∧
      |mesh p I i * (V i j:ℝ)| ≤ jitter (tau (B p)) I.n

namespace Frame
variable (F : Frame p I) (J : LongSlice p q I.n) (L : LongSlice p q 32)

def root (i : Fin I.n) := (F.x i:ℝ)/I.H i + (F.z i:ℝ)/I.H i
def A := spatial (mesh p I) F.X F.Y
def tail (i : Fin I.n) (j : Fin 32) := mesh p I i * ((F.U i j + F.V i j:ℤ):ℝ)

lemma tail_le (i : Fin I.n) (j : Fin 32) : |F.tail i j| ≤ 2*jitter (tau (B p)) I.n := by
  rw [tail,Int.cast_add,mul_add,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (F.extra i j).1 (F.extra i j).2)

def plane : Plane I.n where
  base i := F.root i + (F.A.mulVec J.left i + ∑ j, F.tail i j * L.left j)
  A := stretch F.A J.width
  extra i j := F.tail i j * L.width j

def atReal (s : Vec I.n) (e : Vec 32) (i : Fin I.n) :=
  F.root i + (F.A.mulVec s i + ∑ j, F.tail i j * e j)

theorem image (s : Vec I.n) (e : Vec 32) :
    (F.plane J L).image s e = F.atReal (J.param s) (L.param e) := by
  funext i
  simp only [Plane.image,Plane.root,plane,Pi.add_apply,atReal,LongSlice.param,
    stretch,Matrix.mul_diagonal,mat,Matrix.mulVec,
    dotProduct,mul_add,sum_add_distrib,← mul_assoc]
  ring

end Frame
end DN
end FourTerm
