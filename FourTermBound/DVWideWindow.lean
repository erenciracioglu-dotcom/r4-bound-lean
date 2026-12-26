module

public import FourTermBound.DVDMActive

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL.Packing
open MeasureTheory Grid Local DT Smoothing
attribute [local irreducible] K E B P T rank
variable {p C d : ℕ} {w t δ : ℝ} {I : Box} {f : Pt I.n → ℝ} {U : Fiber I d}
  (call : Call p C δ w t I f U)

def wide (x : Vec d) := cutoff (fun i => x i/4)

include call in
lemma window : DM.Window (wide (d:=d)) (measureLip p) := by
  refine ⟨fun _ => cutoff_cap _,fun x hx i => ?_,?_⟩
  · have hm := cutoff_stop hx i
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hm
    linarith only [hm]
  intro x y r hr h
  apply (cutoff_window call).lip _ _ _ hr
  intro i
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans (h i)

lemma agrees {x : Vec d} {v : ℝ} (hv : 0 < v) (h : block x v) :
    wide (arg x v) = 1 := by
  apply cutoff_flat
  intro i
  rw [arg,abs_div,abs_div,abs_of_pos hv,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact div_le_div_of_nonneg_right ((div_le_one hv).mpr (h i)) (by norm_num)

def occupancy (U : Fiber I d) (c : Vec d) (v : ℝ) :=
  avg I.sites (fun i => indicator (block (value (chartPolys U (idCut I) c) i) v))

def shifted (c : Vec d) (v : ℝ) (x z : Vec d) := wide (DM.read v c (x+z))

include call in
lemma occupy_le (c : Vec d) {z : Vec d} (hz : U.W.mem z) :
    occupancy U c (chartWidth (B p) w) - siteLoss p ≤
      avg I.sites (fun i => shifted c (chartWidth (B p) w) (value U.C i) z) := by
  have he := DM.translate call.quality ((window call).smooth call.dm_prices c) hz
  rw [← pow_mul] at he
  have ht := sub_le_comm.mp ((le_abs_self _).trans he)
  refine le_trans ?_ ht
  apply sub_le_sub_right
  apply avg.mono
  intro i _
  have hx : value (chartPolys U (idCut I) c) i = value U.C i - c := by
    funext k
    simp [value,chartPolys]
  rw [hx,indicator]
  split
  next h => exact (agrees call.dm_prices.hv h).ge
  exact ((window call).cap _).1

end DL.Packing
end FourTerm
