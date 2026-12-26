module

public import FourTermBound.DVDRChosen
public import FourTermBound.DVCXHessian

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

variable {l : ℕ} {κ : ℝ}

/-- The normalized product outputs of DR (1). Each real cube coordinate
occurs in at most one pair. Constants and linear terms account for
affine reindexing of both sides of a progression slice. -/
structure Pairs (a l m : ℕ) (κ : ℝ) where
  row : Fin a → Fin l → Fin m
  col : Fin a → Fin l → Fin m
  rows : ∀ i j i' j', row i j = row i' j' → i = i' ∧ j = j'
  cols : ∀ i j i' j', col i j = col i' j' → i = i' ∧ j = j'
  disjoint : ∀ i j i' j', row i j ≠ col i' j'
  c : Vec a
  shift : Fin a → Vec l
  linear : Fin a → Vec l
  coeff : Fin a → Vec l
  large : ∀ i j, κ ≤ |coeff i j|

namespace Pairs
variable (D : Pairs a l m κ)

def slope (x : Vec m) (i : Fin a) (j : Fin l) :=
  D.shift i j + D.coeff i j*x (D.col i j)

def out (x : Vec m) : Vec a :=
  fun i => D.c i + ∑ j, (D.linear i j*x (D.col i j) + D.slope x i j*x (D.row i j))

lemma slope_cont (i : Fin a) (j : Fin l) : Continuous (fun x => D.slope x i j) := by
  unfold slope
  fun_prop

lemma out_cont : Continuous D.out := by
  unfold out slope
  fun_prop

lemma row_eq {i r : Fin a} {j s : Fin l} :
    D.row i j = D.row r s ↔ i = r ∧ j = s :=
  ⟨D.rows i j r s,by rintro ⟨rfl,rfl⟩; rfl⟩

lemma col_eq {i r : Fin a} {j s : Fin l} :
    D.col i j = D.col r s ↔ i = r ∧ j = s :=
  ⟨D.cols i j r s,by rintro ⟨rfl,rfl⟩; rfl⟩

lemma disjoint' (i : Fin a) (j : Fin l) (r : Fin a) (s : Fin l) :
    D.col i j ≠ D.row r s := Ne.symm (D.disjoint _ _ _ _)

end Pairs
end DR
end FourTerm
