module

public import FourTermBound.DVDHLimits

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

open CX
variable {t : ℕ} {L B : ℝ} {H₀ : AddSubgroup (Vec k)}

def modeScale (b : ℝ) := b^1520
def modeLog (b : ℝ) := b^7700
def modeSlice (b : ℝ) := b^9300

lemma mode_room (hb : 100 ≤ b) : b ≤ modeScale b :=
  le_self_pow₀ (by linarith only [hb]) (by decide)

lemma mode_budget (hb : 100 ≤ b) :
    Budget (modeScale b) (modeLog b) (modeSlice b) := by
  have hp : 1 ≤ b := by linarith only [hb]
  refine ⟨hb.trans (mode_room hb),?_,?_⟩
  · unfold modeScale modeLog
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by decide)
  unfold modeScale modeLog modeSlice
  rw [mul_assoc,← pow_add]
  apply (mul_le_mul_of_nonneg_right
    (by nlinarith only [hb] : 1000 ≤ b^2) (by positivity : 0 ≤ b^(7700+1520))).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ hp (by decide)

lemma mode_space (hb : 100 ≤ b) : 8*firstCost b ≤ modeLog b := by
  have ht : 100*firstCost b ≤ modeLog b := power_step hb (by decide)
  have hp : 0 ≤ firstCost b := by unfold firstCost; positivity
  linarith only [hp,ht]

lemma tiny_room (hb : 100 ≤ b) (ht : (t:ℝ) ≤ 2*b) :
    DI.threshold (modeScale b) ≤ Signal.tiny (12*firstCost b) t/2 := by
  have hp : 100 ≤ firstCost b := hb.trans (le_self_pow₀ (by linarith only [hb]) (by decide))
  have hm : 10000*(b*firstCost b) ≤ (modeScale b)^5 := by
    unfold modeScale
    rw [← pow_mul]
    exact factor_cost hb (by decide)
  have he := mul_le_mul_of_nonneg_right ht (show 0 ≤ firstCost b by linarith only [hp])
  have hv : firstCost b ≤ b*firstCost b :=
    le_mul_of_one_le_left (by linarith only [hp]) (by linarith only [hb])
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left
    (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
    (by exact (exp_pos _).le : 0 ≤ DI.threshold (modeScale b))).trans
  rw [DI.threshold,Signal.tiny,← exp_add,exp_le_exp]
  linarith only [hm,hp,he,hv]

end DH
end FourTerm
