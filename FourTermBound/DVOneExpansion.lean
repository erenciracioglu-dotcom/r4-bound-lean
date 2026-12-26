module

public import FourTermBound.DVOneCenter

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Fejer
open Grid Fourier Integral DJ
variable {k d : ℕ} {F : Test d 1} {b r L : ℝ}

theorem getOne (hl : 2 ≤ L) (hb : 2*b ≤ L) (hm : 10*L ≤ b^5)
    (h : Data F b) : Nonempty (One F b L) := by
  have hp : 0 < scale L := Nat.cast_pos (α:=ℝ) |>.mp ((exp_pos _).trans_le (lower_scale L))
  have hh : ∀ u ∈ rows (points (scale L) 1), smallRow u (exp (10*L)) :=
    fun _ hu i => (rows_bound hu i).trans (upper_scale hl)
  refine ⟨⟨rows (points (scale L) 1),fun u x => (weight (points (scale L) 1) u:ℂ)*coef F u x,
    fun u hu => weighted h (fun i => (hh u hu i).trans (exp_monotone hm))
      (by unfold weight; positivity) (weight_le _ _),hh,one_count hl,?_⟩⟩
  intro x z
  exact (uniform hp h (exp_pos _) x z).trans (one_error hl hb)

lemma one_room (hb : 100 ≤ b) : 2 ≤ b^290 ∧ 2*b^289 ≤ b^290 ∧ 10*b^290 ≤ (b^289)^5 := by
  have hp : 1 ≤ b := by linarith only [hb]
  have hl : b ≤ b^290 := le_self_pow₀ hp (by decide)
  refine ⟨by linarith only [hb,hl],?_,?_⟩
  · rw [show (290:ℕ) = 289+1 by decide,pow_succ' b 289]
    exact mul_le_mul_of_nonneg_right (by linarith only [hb]) (by positivity)
  rw [← pow_mul]
  apply le_trans _ (pow_le_pow_right₀ hp (by decide : 291 ≤ 289*5))
  rw [show (291:ℕ) = 290+1 by decide,pow_succ' b 290]
  exact mul_le_mul_of_nonneg_right (by linarith only [hb]) (by positivity)

def central (hb : 100 ≤ b) (h : Data F (b^289)) : One F (b^289) (b^290) :=
  Classical.choice (getOne (one_room hb).1 (one_room hb).2.1 (one_room hb).2.2 h)

end Fejer
end FourTerm
