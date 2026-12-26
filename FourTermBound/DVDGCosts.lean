module

public import FourTermBound.DVModeProbe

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

def noise (b : ℝ) := b^8000
def allowance (b : ℝ) := 34 * modeSlice b

lemma menu_card (hb : 100 ≤ b) (hd : J.n = 32) (hf : Data A.F b) :
    ((choices A J hb).card:ℝ) ≤ exp (allowance b) := by
  apply (finite_price (mode_budget hb) (whole J) (hf.increase (mode_room hb)) (A:=A)).trans
  apply exp_monotone
  rw [hd,Nat.cast_ofNat]
  unfold allowance
  linarith

lemma tower (hb : 100 ≤ b) :
    100 ≤ (modeScale b)^5 ∧ (modeScale b)^5 ≤ firstCost b * b^100 ∧
    100*(modeScale b)^5 ≤ noise b ∧ noise b ≤ modeSlice b ∧
    100*modeSlice b ≤ b^10000 ∧ b^10000 ≤ b^180000 ∧ 100*b^180000 ≤ rowCost b := by
  have hp : 1 ≤ b := by linarith only [hb]
  unfold modeScale firstCost noise modeSlice rowCost
  rw [← pow_mul,← pow_add]
  exact ⟨hb.trans (le_self_pow₀ hp (by decide)),by exact le_rfl,
    power_step hb (by decide),pow_le_pow_right₀ hp (by decide),
    power_step hb (by decide),pow_le_pow_right₀ hp (by decide),power_step hb (by decide)⟩

lemma list_charge (hb : 100 ≤ b) :
    exp (allowance b)*exp (b^180000) ≤ exp (rowCost b) := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := tower hb
  rw [← exp_add,exp_le_exp]
  unfold allowance
  linarith only [h₁,h₂,h₃,show 0 ≤ modeSlice b by unfold modeSlice; positivity]

lemma thrown (hb : 100 ≤ b) :
    exp (allowance b)*exp (-(b^10000)+noise b) + exp (-(rowCost b)) ≤ exp (-(firstCost b)) := by
  obtain ⟨hp,_,h₀,hn,h₁,h₂,h₃⟩ := tower hb
  have hs : firstCost b ≤ noise b :=
    pow_le_pow_right₀ (by linarith only [hb]) (by decide)
  rw [← exp_add]
  have ht : 2*exp (-(firstCost b)-1) ≤ exp (-(firstCost b)) := by
    apply (mul_le_mul_of_nonneg_right
      (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  apply le_trans _ ht
  rw [two_mul]
  unfold allowance
  apply add_le_add <;> rw [exp_le_exp] <;> linarith only [hp,h₀,hn,h₁,h₂,h₃,hs]

lemma extract_room (hb : 100 ≤ b) :
    exp (-(noise b)) + exp (b^180000)*exp (-(rowCost b)) < DI.threshold (modeScale b)/4 := by
  obtain ⟨hp,_,h₀,hn,h₁,h₂,h₃⟩ := tower hb
  rw [← exp_add,DI.threshold]
  let w := -((modeScale b)^5)-10
  have ht : 2*exp w < exp (-((modeScale b)^5))/4 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_right_comm]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (by linarith only [add_one_le_exp 10] : 2*4 < exp 10) (exp_pos _)) _
    rw [← exp_add,exp_le_exp]
    unfold w
    linarith
  apply lt_of_le_of_lt _ ht
  rw [two_mul]
  unfold w
  apply add_le_add <;> rw [exp_le_exp] <;> linarith only [hp,h₀,hn,h₁,h₂,h₃]

end DH
end FourTerm
