module

public import FourTermBound.DVSpatialLinear
public import FourTermBound.DVCoupledAverage

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing MeasureTheory CX
namespace DQ
variable {j s n a d k q : ℕ} (D : System j s n a d k)
namespace System

def fromIndex (x : Pt D.m) : Pt D.m := D.base + times D.h x

lemma cyclic_index {F : Pt D.m → ℝ} (hf : Cyclic q F) :
    Cyclic q (fun x => F (D.fromIndex x)) := by
  intro x y he
  exact hf _ _ ((Matches.same _ _).add (he.mul.mod (dvd_mul_left q D.h)))

lemma marginal (hq : 0 < q) (hd : q ∣ D.M) {F : Pt D.m → ℝ} (hf : Cyclic q F) :
    avg D.inputs.support F = avg (cube D.m q) (fun x => F (D.fromIndex x)) := by
  rw [D.inputs_avg (cyclic_larger hf hd)]
  exact lift_avg hq D.positive hd (D.cyclic_index hf)

end System
end DQ
end FourTerm
