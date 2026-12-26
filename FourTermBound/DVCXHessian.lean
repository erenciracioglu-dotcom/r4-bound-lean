module

public import FourTermBound.DVCXPartAlgebra

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory
namespace CX
variable {m n : ℕ} {C u : ℝ} {i : Fin m} {f g : Vec m → ℝ}

namespace Form
variable (A : Form m)

def row (j : Fin m) (x : Vec m) := ∑ k, A.H j k * x k

lemma row_poly (j : Fin m) : LinePoly (A.row j) 1 :=
  LinePoly.sum fun k => (LinePoly.coord k).cmul _

lemma grad_poly (j : Fin m) : LinePoly (fun x => A.grad x j) 1 :=
  (LinePoly.const _).add (A.row_poly j)

lemma row_part (j i : Fin m) (x : Vec m) : partD i (A.row j) x = A.H j i := by
  unfold row
  rw [part_sum (F:=fun k y => A.H j k*y k) (fun k => ((LinePoly.coord k).cmul _).1)]
  simp only [fun k => part_scale (LinePoly.coord k).1 (A.H j k),part_coord]
  simp [basis]

lemma hessian (j i : Fin m) (x : Vec m) :
    partD i (fun y => A.grad y j) x = A.H j i := by
  change partD i (fun y => A.l j + A.row j y) x = _
  rw [part_add contDiff_const (A.row_poly j).1,part_const,zero_add,A.row_part]

def component (j : Fin m) (x : Vec m) :=
  A.l j*x j + A.row j x * x j / 2

lemma smooth_component (j : Fin m) : ContDiff ℝ 1 (A.component j) :=
  ((LinePoly.coord j).cmul _).1.add
    ((((A.row_poly j).mul (LinePoly.coord j)).1).div_const 2)

lemma smooth : ContDiff ℝ 1 A.eval :=
  contDiff_const.add (ContDiff.sum fun j _ => A.smooth_component j)

lemma component_part (j i : Fin m) (x : Vec m) :
    partD i (A.component j) x =
      A.l j*basis i j + (A.H i j*x j + A.row j x*basis i j)/2 := by
  unfold component
  rw [part_add ((LinePoly.coord j).cmul (A.l j)).1
    ((((A.row_poly j).mul (LinePoly.coord j)).1).div_const 2),
    part_scale (LinePoly.coord j).1,part_div_const ((A.row_poly j).mul (LinePoly.coord j)).1,
    part_mul (A.row_poly j).1 (LinePoly.coord j).1,A.row_part,part_coord,A.symm j i]

lemma gradient (i : Fin m) (x : Vec m) : partD i A.eval x = A.grad x i := by
  change partD i (fun y => A.c + ∑ j, A.component j y) x = _
  rw [part_add contDiff_const (ContDiff.sum fun j _ => A.smooth_component j),
    part_const,zero_add,part_sum A.smooth_component]
  simp only [A.component_part,sum_add_distrib,← sum_div]
  simp [basis,row,grad]

end Form
end CX
end FourTerm
