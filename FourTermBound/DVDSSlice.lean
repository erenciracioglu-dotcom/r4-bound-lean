module

public import FourTermBound.DVDSChange

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory DT CX
attribute [local irreducible] K E B P T rank
namespace DS

variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

/-- The three blocks of long labels on a fixed slice of common
step S.V.step. The two actual blocks are S.J and S.V. -/
structure Long (O : Outputs S) where
  piv : DN.LongSlice p S.V.step I.n
  extra : DN.LongSlice p S.V.step 32
  other : DN.LongSlice p S.V.step (rest p O.a)

/-- Real outputs of a particular sample, in the units used in DR. -/
structure Model (O : Outputs S) where
  F : DN.Frame p I
  D : DN.Products p O.a (rest p O.a)

structure Factors (O : Outputs S) where
  left : Factor (rest p O.a + outside S) m k
  middle : Factor (I.n + (S.n+S.s)) m k

namespace Long
variable (J : Long O)

def offset : Vec (rest p O.a + outside S) :=
  Fin.append J.other.left
    (Fin.append (Fin.append J.piv.left J.extra.left) (0:Vec (S.n+S.s)))

def length : Vec (rest p O.a + outside S) :=
  Fin.append J.other.width
    (Fin.append (Fin.append J.piv.width J.extra.width) (1:Vec (S.n+S.s)))

theorem point (s : Vec I.n) (e : Vec 32) (u : Pt S.s) (v : Pt S.n) (x : Vec (rest p O.a)) :
    change J.offset J.length (Fin.append x (Return.args (S:=S) s e u v)) =
      Fin.append (J.other.param x)
        (Return.args (S:=S) (J.piv.param s) (J.extra.param e) u v) := by
  unfold offset length Return.args outside
  rw [change_append,change_append,change_append,change_id]
  rfl

end Long

namespace Model
variable (W : Model O) (J : Long O) (G : Factors O)

def plane := W.F.plane J.piv J.extra

def realize (hb : 100 ≤ B p) : Return O where
  V := W.plane J
  ℓ := rest p O.a
  size := rest_size _ _ _ _
  D := W.D.normalize J.other hb
  left := G.left.compose J.offset J.length
  middle := G.middle

lemma output (hb : 100 ≤ B p) (x : Vec (rest p O.a)) :
    (W.realize J G hb).D.out x = W.D.out (J.other.param x) :=
  W.D.normalized J.other hb x

end Model
end DS
end FourTerm
