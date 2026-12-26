module

public import FourTermBound.DVHatUniform
public import FourTermBound.DVHatPrice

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
variable {X Y : Table I.n j} {W : Table I.n j → ℂ}

lemma site_position (hh : 0 ≤ h)
    (hx : ∀ i, |normalized I x i - normalized I y i| ≤ h)
    (hy : ∀ i, |normalizedError A x i - normalizedError A y i| ≤ h) :
    ∀ i, |position A x i - position A y i| ≤ h := by
  rintro (i|i)
  · change |normalized I x i/2-normalized I y i/2| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hx i,hh]
  exact hy i

include call in
lemma grid_lip (A : Chart p w U) (hb : B p ≤ b) :
    Fintype.card (Slots A)*(2*(resolution b:ℝ)) ≤ exp (b^46) := by
  have hl := A.big.trans hb
  have h : 1 ≤ b := by linarith
  apply (mul_le_mul (slots_small A hb call)
    (mul_le_mul_of_nonneg_left (resolution_hi hl) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by positivity)).trans
  have hg := le_self_pow₀ h (by decide : (45:ℕ) ≠ 0)
  have ht : 4*b ≤ exp (2*b^45) := by
    rw [two_mul,exp_add]
    exact mul_le_mul (by linarith only [hg,hl,add_one_le_exp (b^45)])
      (by linarith only [hg,add_one_le_exp (b^45)]) (by positivity) (exp_pos _).le
  rw [show 2*b*(2*exp (2*b^45)) = 4*b*exp (2*b^45) by ring]
  apply (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_monotone (by linarith only [power_step hl (by decide : 45 < 46),hg,hl])

include call in
lemma anchor_move (hb : B p ≤ b) (v : Mark A q)
    (hm : matchesAt A q x y) (hh : 0 ≤ h)
    (hx : ∀ i, |normalized I x i - normalized I y i| ≤ h)
    (hy : ∀ i, |normalizedError A x i - normalizedError A y i| ≤ h) :
    ‖(anchor A (resolution b) x v:ℂ)-(anchor A (resolution b) y v:ℂ)‖ ≤ exp (b^46)*h := by
  apply (Hat.tile_move (M:=resolution b) (residue_eq.mpr hm) (site_position hh hx hy) v).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (grid_lip call A hb) hh

lemma unit_product {α β γ δ : ℂ} (hα : ‖α‖ ≤ 1) (hδ : ‖δ‖ ≤ 1) :
    ‖α*β-γ*δ‖ ≤ ‖α-γ‖+‖β-δ‖ := by
  rw [show α*β-γ*δ = (α-γ)*δ+α*(β-δ) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hδ)
    (mul_le_of_le_one_left (norm_nonneg _) hα)

end LiftLaw
end DN
end FourTerm
