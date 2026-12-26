module

public import FourTermBound.DVDeckAxes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory Cover Cover.Block
open scoped ENNReal

namespace Whole
variable {α ι γ σ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype γ]
  [DecidableEq γ] [Countable σ] {e : α ↪ ι} {R : Matrix α ι ℤ}
  {M : Matrix γ γ ℝ} {f : γ → (ι → ℝ) → ℝ}

def upper {S : Type} (e : α ↪ ι) (x : ι × γ → S) (p : α × γ) := x (e p.1,p.2)
def lower {S : Type} (e : α ↪ ι) (x : ι × γ → S) (p : Free e × γ) := x (incl e p.1,p.2)

def piece (e : α ↪ ι) (v : α × γ → ℝ) (t : Free e × γ → ℝ) (p : ι × γ) :=
  unsplit e (take v p.2,take t p.2) p.1

omit [DecidableEq α] [Fintype ι] [Fintype γ] [DecidableEq γ] in
lemma up_piece (e : α ↪ ι) (v : α × γ → ℝ) (t : Free e × γ → ℝ) :
    upper e (piece e v t) = v :=
  funext fun p => unsplit_left e (take v p.2) (take t p.2) p.1

omit [DecidableEq α] [Fintype ι] [Fintype γ] [DecidableEq γ] in
lemma down_piece (e : α ↪ ι) (v : α × γ → ℝ) (t : Free e × γ → ℝ) :
    lower e (piece e v t) = t :=
  funext fun p => unsplit_right e (take v p.2) (take t p.2) p.1

omit [DecidableEq α] [Fintype ι] [Fintype γ] [DecidableEq γ] in
lemma back (e : α ↪ ι) (x : ι × γ → ℝ) :
    piece e (upper e x) (lower e x) = x :=
  Block.ext fun i => unsplit_back e (take x i)

def breakUp (e : α ↪ ι) :
    (ι × γ → ℤ) ≃ (α × γ → ℤ) × (Free e × γ → ℤ) where
  toFun z := (upper e z,lower e z)
  invFun q p := join e (take q.2 p.2) (take q.1 p.2) p.1
  left_inv z := Block.ext fun i => Split.split e (take z i)
  right_inv q := Prod.ext (funext fun p => fst e (take q.2 p.2) (take q.1 p.2) p.1)
    (funext fun p => snd e (take q.2 p.2) (take q.1 p.2) p.1)

omit [DecidableEq α] [Fintype γ] [DecidableEq γ] in
lemma split_out (e : α ↪ ι) (R : Matrix α ι ℤ) (x : ι × γ → ℝ) (i : γ) :
    (real R).mulVec (take x i) =
      mapOut (left e R) (right e R) (take (upper e x) i) (take (lower e x) i) := by
  have h := mul_real e (real R) (take x i ∘ e) (take x i ∘ incl e)
  rw [unsplit_back] at h
  exact h

omit [DecidableEq α] in
lemma projected (e : α ↪ ι) (R : Matrix α ι ℤ) (x : ι × γ → ℝ) (i : γ) :
    take (mapOut (wide γ (left e R)) (wide γ (right e R)) (upper e x) (lower e x)) i =
      (real R).mulVec (take x i) := by
  rw [mapOut,take_add,take_real,take_real,split_out e,mapOut]

omit [DecidableEq α] in
lemma lengths (e : α ↪ ι) :
    Fintype.card α + Fintype.card (Free e) = Fintype.card ι := by
  rw [← Fintype.card_sum,Fintype.card_congr (order e)]

end Whole
end FiberSum.Split
end FourTerm
