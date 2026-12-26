module

public import FourTermBound.DVHuberLearn

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DG.Huber
variable {R x y z : ℝ}

variable {α ι : Type} {s : Finset α} {f g : α → ℝ} {δ : ℝ} {n : ℕ}

lemma mean_tail (hr : 0 < R) (hc : energy s R f ≤ 1) :
    avg s (fun x => |f x - R*normalized R f x|) ≤ 1/R := by
  rw [le_div_iff₀ hr,mul_comm,← avg.mul]
  apply le_trans _ hc
  apply avg.mono
  intro i _
  rw [normalized,mul_div_cancel₀ _ hr.ne']
  exact tail hr.le _

lemma initial (hs : s.Nonempty) (hr : 0 ≤ R) (hf : ∀ x ∈ s, |f x| ≤ 1) :
    energy s R f ≤ 1 :=
  avg.bound hs fun i hi => start hr (hf i hi)

end DG.Huber
end FourTerm
