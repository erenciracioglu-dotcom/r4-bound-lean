module

public import FourTermBound.DVCXAxis

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {s ε X : ℝ}

def path (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin a)
    (t : ℝ) (x : Vec m) : Vec a × Vec b := (t • basis i + values P x,values Q x)

def inDirection (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin a)
    (F : Trial a b) (t : ℝ) (x : Vec m) :=
  fderiv ℝ F (path P Q i t x) (basis i,0)

lemma values_smooth (P : Fin a → Form m) : ContDiff ℝ 1 (values P) := by
  apply contDiff_pi.mpr
  intro i
  unfold values Form.eval
  fun_prop

lemma path_smooth (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin a) :
    ContDiff ℝ 1 (Function.uncurry (path P Q i)) := by
  unfold path Function.uncurry
  have hp := values_smooth P
  have hq := values_smooth Q
  fun_prop

lemma direction_continuous {F : Trial a b} (h : ContDiff ℝ 1 F) (i : Fin a) :
    Continuous (Function.uncurry (inDirection P Q i F)) := by
  exact ((h.continuous_fderiv one_ne_zero).comp (path_smooth P Q i).continuous).clm_apply
    continuous_const

lemma direction_deriv {F : Trial a b} (h : ContDiff ℝ 1 F) (i : Fin a) (x : Vec m) (t : ℝ) :
    HasDerivAt (fun v => F (path P Q i v x)) (inDirection P Q i F t x) t := by
  have hp : HasDerivAt (fun u : ℝ => u • basis i + values P x) (basis i) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (basis i)).add_const (values P x)
  have hq : HasDerivAt (fun u => path P Q i u x) (basis i,0) t :=
    hp.prodMk (hasDerivAt_const _ _)
  exact ((h.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hq)

end CX
end FourTerm
