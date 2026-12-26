module

public import FourTermBound.DVOutputSites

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

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

namespace Kinds
variable (G : Kinds A) 

def latticeAt (x : LongTable A j) (y : ActualTable A j) (i : Fin A.a) :=
  match G.kind i with
  | none => (square (rows (combine x y))).range
  | some Y => largeImage Y x y

def charge (L : AddSubgroup (Pos j → ℤ)) (z : Pos j → ℤ) :=
  if z ∈ L then (L.index:ℝ) else 0

def fee (x : LongTable A j) (y : ActualTable A j) (Z : Table I.n j) (i : Fin A.a) :=
  charge (G.latticeAt x y i) (integerWord A (A.deck i) Z)

lemma lattice_same (h : passes D hj b x) (he : pattern x y = pattern x y₀) (i : Fin A.a) :
    G.latticeAt x y i = G.latticeAt x y₀ i := by
  unfold latticeAt
  split
  · exact (pattern_lattices h he).2
  exact large_pattern h _ he

lemma identified (h : passes D hj b x) (he : pattern x y = pattern x y₀) (Z : Table I.n j) (i) :
    G.fee x y Z i = G.fee x y₀ Z i := by
  rw [fee,fee,G.lattice_same h he]

lemma covers_at (h : passes D hj b x) (y : ActualTable A j) (i : Fin A.a) :
    Covers (G.latticeAt x y i) (modulus x) := by
  rw [latticeAt]
  split
  · exact (covers h y).2
  exact large_covers h _ _

lemma matched (h : passes D hj b x) (hm : Match A (modulus x) Z Z')
    (y : ActualTable A j) (i : Fin A.a) : G.fee x y Z i = G.fee x y Z' i := by
  have he := (G.covers_at h y i).modular (same_word hm (A.deck i))
  simp only [fee,charge,he]

lemma fee_cap (hb : B p ≤ b) (h : passes D hj b x) (y : ActualTable A j) (Z : Table I.n j) (i) :
    |G.fee x y Z i| ≤ exp (b^5) := by
  have h1 : ((G.latticeAt x y i).index:ℝ) ≤ exp (14*b^4) := by
    rw [latticeAt]
    split
    · exact (index_cost h y).2.2.2
    exact (large_index h _ y).2
  rw [fee,charge]
  split
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    apply h1.trans
    apply exp_monotone
    linarith only [power_step (A.big.trans hb) (by decide : 4 < 5),
      show 0 ≤ b^4 by positivity]
  rw [abs_zero]
  exact (exp_pos _).le

end Kinds
end LiftLaw
end DN
end FourTerm
