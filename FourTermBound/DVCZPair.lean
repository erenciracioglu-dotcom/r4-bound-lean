module

public import FourTermBound.DVCZLaw
public import FourTermBound.AEPads

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
variable {G I : Type} [Fintype G] [Fintype I]

namespace Law
variable {μ ν : Law G} {f g : G → ℝ} {v w : ℝ}

variable [AddCommGroup G]

def pair (μ : Law G) : Law G where
  prob x := μ.mean fun y => μ.prob (x+y)
  nn x := μ.nonneg fun _ => μ.nn _
  total := by
    rw [← swap_sum μ univ (fun x y => μ.prob (y+x))]
    have hh (x : G) : ∑ y, μ.prob (y+x) = 1 :=
      (Equiv.sum_comp (Equiv.addRight x) μ.prob).trans μ.total
    simp only [hh,const]

lemma pair_mean (μ : Law G) (f : G → ℝ) :
    μ.pair.mean f = μ.mean (fun x => μ.mean (fun y => f (x-y))) := by
  change ∑ z, μ.mean (fun y => μ.prob (z+y)) * f z = _
  simp only [← right]
  rw [← swap_sum μ univ (fun y z => μ.prob (z+y)*f z),swap μ μ (fun x y => f (x-y))]
  apply congrArg μ.mean
  ext y
  unfold mean
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => μ.prob x * f (x-y))]
  exact sum_congr rfl fun x _ => by change _ = μ.prob (x+y)*f (x+y-y); rw [add_sub_cancel_right]

lemma pair_shift (μ : Law G) {z : G} (h : ∀ x, μ.prob (x+z) ≤ v * μ.prob x) (x : G) :
    μ.pair.prob (x+z) ≤ v * μ.pair.prob x := by
  change μ.mean (fun y => μ.prob (x+z+y)) ≤ v * μ.mean (fun y => μ.prob (x+y))
  rw [← left]
  exact μ.mono fun y => by rw [add_right_comm]; exact h _

end Law
end CZ
end FourTerm
