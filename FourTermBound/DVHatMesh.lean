module

public import FourTermBound.DVHatSite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

namespace LiftLaw
variable (call : Call p C δ w t I f U)

variable {Q : ℕ} {x y : Pt I.n} {h : ℝ} {e : Assign A j q}

variable {M : ℕ}

def resolution (b : ℝ) := ⌈exp (b^45)⌉₊

lemma resolution_low (hb : 100 ≤ b) : 2 ≤ resolution b := by
  have h := Nat.le_ceil (exp (b^45))
  have hl := le_self_pow₀ (show 1 ≤ b by linarith) (by decide : (45:ℕ) ≠ 0)
  exact_mod_cast (show 2 ≤ (resolution b:ℝ) by
    unfold resolution; linarith only [h,hb,hl,add_one_le_exp (b^45)])

lemma resolution_hi (hb : 100 ≤ b) : (resolution b:ℝ) ≤ exp (2*b^45) := by
  have hl := le_self_pow₀ (show 1 ≤ b by linarith) (by decide : (45:ℕ) ≠ 0)
  have hh : 2 ≤ exp (b^45) := by linarith only [hb,hl,add_one_le_exp (b^45)]
  rw [two_mul,exp_add]
  unfold resolution
  nlinarith only [hh,Nat.ceil_lt_add_one (exp_pos (b^45)).le]

lemma resolution_error (hb : 100 ≤ b) :
    exp (b^35)*(2/resolution b) ≤ exp (-(b^40)) := by
  have hM := resolution_low hb
  have hp : 0 < (resolution b:ℝ) := by exact_mod_cast (by omega : 0 < resolution b)
  rw [← mul_div_assoc,div_le_iff₀ hp]
  apply (mul_le_mul_of_nonneg_left (show 2 ≤ exp b by linarith only [hb,add_one_le_exp b])
    (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (exp_pos _).le)
  rw [← exp_add,← exp_add]
  have h : 1 ≤ b := by linarith
  exact exp_monotone (by
    linarith only [power_step hb (by decide : 40 < 45),pow_le_pow_right₀ h (by decide : 35 ≤ 40),
      le_self_pow₀ h (by decide : (40:ℕ) ≠ 0),hb])

lemma slot_count (A : Chart p w U) : Fintype.card (Slots A) = I.n+d := by
  simp [Slots]

lemma slots_small (A : Chart p w U) (hb : B p ≤ b) (call : Call p C δ w t I f U) :
    (Fintype.card (Slots A):ℝ) ≤ 2*b := by
  rw [slot_count,Nat.cast_add]
  have he := A.parameters.dim call
  have hi : I.n ≤ A.total := by unfold Chart.total Chart.longs; omega
  have hn : (I.n:ℝ) ≤ B p := (Nat.cast_le.mpr hi).trans he
  linarith only [hn,call.capacity,hb]

lemma label_price [NeZero q] (hb : 100 ≤ b) (hq : (q:ℝ) ≤ exp (b^6)) :
    ((Hat.labels (resolution b) q).card:ℝ) ≤ exp (b^46) := by
  have hp : 1 ≤ b := by linarith
  rw [Hat.label_count]
  push_cast
  have hh : 2*((resolution b:ℝ)+1)+1 ≤ exp (3*b^45) := by
    have hl := le_self_pow₀ hp (by decide : (45:ℕ) ≠ 0)
    have hh : 5 ≤ exp (b^45) := by linarith only [hb,hl,add_one_le_exp (b^45)]
    rw [show 3*b^45 = b^45+2*b^45 by ring,exp_add]
    nlinarith only [resolution_hi hb,mul_le_mul_of_nonneg_right hh (exp_pos (2*b^45)).le,
      one_le_exp (show 0 ≤ 2*b^45 by positivity)]
  apply (mul_le_mul hq hh (by positivity) (exp_pos _).le).trans
  rw [← exp_add]
  apply exp_monotone
  linarith only [power_step hb (by decide : 45 < 46),
    pow_le_pow_right₀ hp (by decide : 6 ≤ 45),one_le_pow₀ hp (n:=6)]

end LiftLaw
end DN
end FourTerm
