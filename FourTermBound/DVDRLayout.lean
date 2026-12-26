module

public import FourTermBound.DVDRFill
public import FourTermBound.DVDRRefresh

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

namespace Pairs
variable (D : Pairs a l m κ)

variable (hl : 2 ≤ l)

def plane (hl : 2 ≤ l) (x : Vec m) : Plane a where
  c := D.out (D.replace (D.positions hl x) x 0 0)
  slope i := D.slope x i ((D.positions hl x).val.1 i)
  second i := D.slope x i ((D.positions hl x).val.2 i)

def view (hl : 2 ≤ l) (x : Vec m) : View a m where
  A := D.plane hl x
  join := D.fill (D.positions hl x) x
  measurable := (D.fill_meas _).comp ((measurable_const (a:=x)).prodMk measurable_id)
  inside := D.fill_box _ x
  close := D.fill_close _ x

def resampling : Resampling (D.view hl) where
  ι := Label a l
  finite := inferInstance
  label := D.positions hl
  meas := D.positions_classes hl
  slots := D.slots
  stable := D.stable hl
  eval x hx s t := by
    change D.fill _ x s t = _
    rw [fill,ite_eq_left hx]
    rfl

lemma out_replace (j : Label a l) (x : Vec m) (s t : Vec a) (i : Fin a) :
    D.out (D.replace j x s t) i = D.out (D.replace j x 0 0) i +
      D.slope x i (j.val.2 i)*t i + D.slope x i (j.val.1 i)*s i := by
  simp only [out,D.keep_col,D.keep_slope]
  have he (k : Fin l) := D.insert_row j x s t i k
  simp only [he,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  ring

theorem correct : Correct (D.view hl) D.out := by
  intro x hx s t
  ext i
  change D.out (D.fill (D.positions hl x) x s t) i = _
  rw [fill,ite_eq_left hx]
  exact D.out_replace _ _ _ _ _

end Pairs
end DR
end FourTerm
