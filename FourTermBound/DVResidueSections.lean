module

public import FourTermBound.DVSpatialLinear

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DQ
variable {j s n m a d k : ℕ} (D : System j s n a d k)
namespace System
variable {f : Pt D.m → ℝ}

lemma input_translate (hf : Cyclic D.M f) (r : Pt D.m) (hr : Matches D.h r D.base) :
    avg (cube D.m D.M) (fun z => f (r + times D.h z)) = avg D.inputs.support f := by
  obtain ⟨t,rfl⟩ := match_point hr
  have hc := cyclic_larger (D.input_cyclic hf) (Nat.div_dvd_of_dvd D.divides)
  rw [D.inputs_avg hf]
  simpa only [times_add,add_assoc,add_comm (times D.h t)] using shift_avg D.positive hc t

theorem across_cover (hf : Cyclic D.M f) :
    avg D.inputs.support f = (D.h:ℝ)^D.m *
      avg (cube D.m D.M) (fun r => if Matches D.h r D.base then f r else 0) := by
  let g := fun r => if Matches D.h r D.base then f r else 0
  have hg : Cyclic D.M g := by
    intro x y h
    unfold g
    rw [(h.mod D.divides).iff (Matches.same _ D.base),hf _ _ h]
  have hu (r : Pt D.m) : avg (cube D.m D.M) (fun z => g (r+times D.h z)) =
      if Matches D.h r D.base then avg D.inputs.support f else 0 := by
    have hh (z) : Matches D.h (r+times D.h z) r := by
      simpa using (Matches.same D.h r).add (times_zero D.h z)
    by_cases hr : Matches D.h r D.base
    · simp only [g,ite_eq_left hr,ite_eq_left ((hh _).trans hr),D.input_translate hf r hr]
    have he (z) : ¬ Matches D.h (r+times D.h z) D.base :=
      fun h => hr ((hh z).symm.trans h)
    simp only [g,ite_eq_right hr,ite_eq_right (he _),avg.const (cube_nonempty D.m D.positive)]
  have hx := avg.commute (cube D.m D.M) (cube D.m D.M) (fun z r => g (r+times D.h z))
  simp_rw [hu,shift_avg D.positive hg,avg.const (cube_nonempty _ D.positive)] at hx
  have hm : Cyclic D.h (fun r => if Matches D.h r D.base then avg D.inputs.support f else 0) := by
    intro x y h
    simp only [h.iff (Matches.same _ D.base)]
  rw [lift_avg D.step D.positive D.divides hm,match_avg D.step] at hx
  change _ = _ * avg (cube D.m D.M) g
  rw [hx,mul_div_cancel₀ _ (by exact_mod_cast pow_ne_zero D.m D.step.ne')]
end System
end DQ
end FourTerm
