module

public import FourTermBound.DVCXOthers
public import FourTermBound.DVCXWeighted
public import Mathlib.Analysis.Calculus.Deriv.Prod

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

variable {i : Fin a} {z u : ℝ}

def jac (P : Fin a → Form m) (Q : Fin b → Form m) (k : Fin m) (x : Vec m) : Coefs a b :=
  (fun j => (P j).grad x k,fun j => (Q j).grad x k)

lemma values_line (P : Fin a → Form m) (k : Fin m) (x : Vec m) :
    HasDerivAt (fun t : ℝ => values P (x+t • basis k)) (fun j => (P j).grad x k) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  exact (P j).gradient k x ▸ part_zero (P j).smooth k x

lemma jac_line (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin a) (r : ℝ)
    (k : Fin m) (x : Vec m) :
    HasDerivAt (fun t : ℝ => path P Q i r (x+t • basis k)) (jac P Q k x) 0 :=
  ((values_line P k x).const_add (r • basis i)).prodMk (values_line Q k x)

lemma trial_smooth {F : Trial a b} (hf : ContDiff ℝ 1 F) (r : ℝ) :
    ContDiff ℝ 1 (fun y => F (path P Q i r y)) :=
  hf.comp ((contDiff_const.add (values_smooth P)).prodMk (values_smooth Q))

lemma trial_part {F : Trial a b} (hf : ContDiff ℝ 1 F) (r : ℝ)
    (k : Fin m) (x : Vec m) :
    partD k (fun y => F (path P Q i r y)) x =
      fderiv ℝ F (path P Q i r x) (jac P Q k x) := by
  have h := ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0
    (jac_line P Q i r k x))
  simp only [zero_smul,add_zero] at h
  exact (part_zero (trial_smooth hf r) k x).unique h

end CX
end FourTerm
