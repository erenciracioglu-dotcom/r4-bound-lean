module

public import FourTermBound.DVJointSpatial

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

lemma sides (h : Quality U (b^2)) (hb : 100 ≤ b) (hs : 2*(q:ℝ) ≤ exp b) (i : Fin I.n) :
    2*(q:ℝ)/I.H i ≤ exp (-(b^3)) := by
  have hp : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  rw [div_le_iff₀ hp]
  apply hs.trans
  rw [← le_log_iff_exp_le (by positivity),log_mul (exp_pos _).ne' hp.ne',log_exp]
  obtain ⟨L,hL,hl,_⟩ := h.ok
  have h₁ : 1 ≤ b := by linarith only [hb]
  rw [← pow_mul] at hL
  have h₄ : b^4 ≤ L := (pow_le_pow_right₀ h₁ (by decide : 4 ≤ 2*18)).trans hL
  have h₅ := (h₄.trans (le_self_pow₀ ((one_le_pow₀ h₁).trans h₄)
    (by decide : (10:ℕ) ≠ 0))).trans (hl i)
  linarith only [hb,power_step hb (by decide : 3 < 4),h₅,
    le_self_pow₀ h₁ (by decide : (3:ℕ) ≠ 0)]

lemma spatial_cost (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b) :
    exp b*(n*exp (-(b^3))+exp (-(b^3))) ≤ exp (-(b^2)) := by
  rw [← add_one_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((add_le_add hn (le_refl 1)).trans (add_one_le_exp b)) (exp_pos _).le) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 2 < 3),hb,
    le_self_pow₀ (by linarith only [hb] : 1 ≤ b) (by decide : (2:ℕ) ≠ 0)]

theorem joint_bound (h : Quality U (b^2)) (hb : 100 ≤ b)
    (hn : ((d+(I.n+I.n):ℕ):ℝ) ≤ b) (hp : 0 < q) (hs : 2*(q:ℝ) ≤ exp b)
    (hf : Joint U.W q b F) (hi : Integral U.W μ T F G) {z : Vec d} (hz : U.W.mem z) :
    |siteAvg U F z - independentMean q G| ≤ 2*exp (-(b^2)) := by
  have hn' : (I.n:ℝ) ≤ b := (Nat.cast_le.mpr (by omega : I.n ≤ d+(I.n+I.n))).trans hn
  rw [two_mul]
  apply (abs_sub_le _ _ _).trans
  exact add_le_add (integrate h hb hn hp hs hf hi hz)
    ((spatial hf hi hp (sides h hb hs) (exp_pos _).le).trans (spatial_cost hb hn'))

end Joint
end DM
end FourTerm
