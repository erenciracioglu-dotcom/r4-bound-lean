module

public import FourTermBound.DVJointBound
public import FourTermBound.DVSpatialCosts

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n q : ℕ} {U : Fiber I d} {b : ℝ}

open Smoothing
variable {W : Kernel d} {r : ℝ}



namespace Joint
variable {F : Pt I.n → Vec I.n → Vec d → ℝ}

open MeasureTheory CX
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Vec d} {G : Pt I.n → Vec I.n → ℝ}


variable {ε : ℝ}

attribute [local irreducible] K E B P
variable {p C : ℕ} {w t δ : ℝ} {f : Pt I.n → ℝ} (call : Call p C δ w t I f U)

include call in
theorem prepared (hp : 0 < q) (hs : (q:ℝ) ≤ exp (P p^6))
    (hf : Joint U.W q (P p^8) F) (hi : Integral U.W μ T F G) {z : Vec d} (hz : U.W.mem z) :
    |siteAvg U F z - independentMean q G| ≤ exp (-(P p^15)) := by
  have h := call.high_P
  have h₀ : 100 ≤ P p := by linarith only [h]
  have h₁ : 1 ≤ P p := by linarith only [h]
  have he := power_step h₀ (by decide : 1 < 8)
  rw [pow_one] at he
  have hb : 100 ≤ P p^8 := by linarith only [h,he]
  have hn : ((d+(I.n+I.n):ℕ):ℝ) ≤ P p^8 := by
    push_cast
    linarith only [he,call.capacity,call.dimension,call.B_P,h]
  have hh : Quality U ((P p^8)^2) := by
    refine ⟨hb.trans (le_self_pow₀ (by linarith only [hb]) (by decide)),
      (call.dimension.trans call.B_P).trans ?_,K p,?_,call.long,call.ranked⟩
    · rw [← pow_mul]
      exact le_self_pow₀ h₁ (by decide)
    rw [← pow_mul,← pow_mul]
    exact (pow_le_pow_right₀ h₁ (by decide : 8*(2*18) ≤ 1000)).trans call.late.rank
  have hq : 2*(q:ℝ) ≤ exp (P p^8) := by
    apply (mul_le_mul (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
      hs (by positivity) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [power_step h₀ (by decide : 6 < 8),one_le_pow₀ h₁ (n:=6)]
  apply (joint_bound hh hb hn hp hq hf hi hz).trans
  apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,← pow_mul]
  linarith only [power_step h₀ (by decide : 15 < 8*2),one_le_pow₀ h₁ (n:=15)]

end Joint
end DM

end FourTerm
