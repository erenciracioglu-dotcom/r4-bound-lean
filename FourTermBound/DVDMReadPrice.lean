module

public import FourTermBound.DVDMContrast

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



open Filter
variable {D : Vec O.a → ℝ}

lemma reach_cost (hb : 100 ≤ B p) (ha : (O.a:ℝ) ≤ B p) :
    1 ≤ reach (B p)^O.a * exp (B p^5) := by
  rw [reach,← exp_nat_mul,← exp_add,one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ B p^4 by positivity)]

lemma read_cost (hb : 100 ≤ B p) (S : Setup p w U m k) :
    S.μ*exp (B p^5)*exp (-(B p^80)/3)*exp (B p^5) +
      S.μ*exp (B p^5)*exp (-(2*E p)) + siteLoss p * contrastCap (B p) ≤
        S.μ * exp (-(B p^80)/4) := by
  let L := -(B p^80)/4 - 3
  have he := dm_long hb
  have h₅ := dm_power hb (by decide : 5 ≤ 10^25)
  have h₈ := dm_power hb (by decide : 80 ≤ 10^25)
  have h₁ : exp (B p^5)*exp (-(B p^80)/3)*exp (B p^5) ≤ exp L := by
    rw [← exp_add,← exp_add,exp_le_exp]
    unfold L
    linarith only [power_step hb (by decide : 5 < 80),
      le_self_pow₀ (by linarith only [hb] : 1 ≤ B p) (by decide : (5:ℕ) ≠ 0),hb]
  have h₂ : exp (B p^5)*exp (-(2*E p)) ≤ exp L := by
    rw [← exp_add,exp_le_exp]
    unfold L
    linarith only [h₅,h₈,he]
  have h₃ : exp (-(100*E p)) * contrastCap (B p) ≤ exp L := by
    rw [contrastCap]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1])
        (exp_pos _).le) (exp_pos _).le).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    unfold L
    linarith only [h₈,he,dm_power hb (by decide : 12 ≤ 10^25)]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Strip.loss hb S)
    (zero_le_one.trans (cap_one (B p))))).trans
  simp only [mul_assoc S.μ,← mul_add]
  apply mul_le_mul_of_nonneg_left _ S.μ_pos.le
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  rw [show exp L+exp L+exp L = exp L*3 by ring]
  apply (mul_le_mul_of_nonneg_left
    (show 3 ≤ exp 3 by linarith only [add_one_le_exp 3]) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  unfold L
  linarith only

end DT
end FourTerm
