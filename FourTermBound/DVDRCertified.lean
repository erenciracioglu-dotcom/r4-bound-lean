module

public import FourTermBound.DVDRLayout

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

lemma second_meas (i : Fin a) : Measurable (fun x => (D.view hl x).A.second i) :=
  (D.positions_classes hl).use (f:=fun j x => D.slope x i (j.val.2 i))
    (fun j => (D.slope_cont i (j.val.2 i)).measurable)

lemma family : Family (D.view hl) := by
  constructor
  · apply (D.positions_classes hl).use
      (f:=fun j x => D.out (D.replace j x 0 0))
    intro j
    have hc : Continuous (fun x : Vec m => (x,(0:Vec a),(0:Vec a))) := by fun_prop
    exact (D.out_cont.comp ((D.fresh_cont j).comp hc)).measurable
  · apply Measurable.of_eval
    intro i
    exact (D.positions_classes hl).use (f:=fun j x => D.slope x i (j.val.1 i))
      (fun j => (D.slope_cont i (j.val.1 i)).measurable)
  · exact Measurable.of_eval (D.second_meas hl)
  exact ((D.positions_classes hl).comp (show Measurable (fun w : Pool m a => w.1)
    from measurable_fst)).use (f:=fun j w => D.fill j w.1 w.2.1 w.2.2) D.fill_meas

def selection : Chosen (D.view hl) l κ where
  coord := D.col
  sep i := fun j k h => (D.cols i j i k h).2
  coeff := D.coeff
  shift := D.shift
  large := D.large
  meas := D.second_meas hl
  top x i := main_le hl (D.slope x i) (nextIndex hl (D.slope x i))
  ordering x i := ⟨mainIndex hl (D.slope x i),fun k hk => next_le hl (D.slope x i) k hk⟩

end Pairs
end DR
end FourTerm
