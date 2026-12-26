module

public import FourTermBound.DVLipBudget

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX

lemma dens_price (hx : 100 ≤ B p) : exp (B p^12) ≤ reserveLip p := by
  rw [reserveLip,exp_le_exp]
  apply le_trans _ ((le_div_iff₀' (by norm_num : (0:ℝ)<100)).mpr (lip_room hx))
  exact pow_le_pow_right₀ (by linarith only [hx]) (by decide)

lemma pivot_price (hx : 100 ≤ B p) {a : ℕ} (ha : (a:ℝ) ≤ B p) :
    exp (B p^12) * (reserveLip p^10 + 16*a) ≤ reserveLip p^20 := by
  have hv := priceBounds hx
  have h : 1 ≤ reserveLip p := by linarith only [hv.size]
  have h₁ : 16*(a:ℝ) ≤ reserveLip p^10 := by
    apply le_trans _ (pow_le_pow_right₀ h (by decide : 2 ≤ 10))
    rw [sq]
    have h₂ : 16 ≤ reserveLip p := by linarith only [hx,hv.data]
    exact mul_le_mul h₂ (ha.trans hv.data) (by positivity) (by linarith only [h])
  have h₂ : reserveLip p^10 + 16*a ≤ reserveLip p^11 := by
    rw [pow_succ]
    linarith only [h₁,mul_le_mul_of_nonneg_left hv.size (by positivity : 0 ≤ reserveLip p^10)]
  apply (mul_le_mul (dens_price hx) h₂ (by positivity) (by linarith only [h])).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ h (by decide)

end DT
end FourTerm
