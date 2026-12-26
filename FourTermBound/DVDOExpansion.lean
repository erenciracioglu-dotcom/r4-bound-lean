module

public import FourTermBound.DVDOAssignments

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

namespace LiftLaw
open Cubes Cubes.Count
variable (H : LiftLaw A) (call : Call p C δ w t I f U) {j : ℕ}
  {X : Cubes.Data A.total j}
variable {g : Face j → Pt I.n → ℂ} {V : Progressions A.total}
  {D : Products p A.a (DS.rest p A.a)}
variable {r : ℝ} {Φ : Table A.total j → A.Coeff → ℝ}
variable {x : LongTable A j} {hj : j ≤ 3}

/-- A finite sum of products of site twists, approximating the
actual residue-restricted average with its unconditioned mass. -/
def Expansion (call : Call p C δ w t I f U) (V : Progressions A.total)
    (b : ℝ) (Φ : Table A.total j → A.Coeff → ℝ)
    (x : LongTable A j) (m : Assign A j (modulus x)) :=
  ∃ (N : ℕ) (z : Fin N → ℂ) (τ : Fin N → Face j → Pt I.n → ℂ),
    (∑ i, ‖z i‖) ≤ exp (b^58) ∧ (∀ i s, Twist A (b^60) (τ i s)) ∧
    ∀ g : Face j → Pt I.n → ℂ, (∀ s y, ‖g s y‖ ≤ 1) →
    ‖assigned call V g Φ x m - ∑ i, z i * spatialScore I g (τ i)‖ ≤ exp (-(b^8))

variable {call : Call p C δ w t I f U}

theorem Expansion.estimate {m : Assign A j (modulus x)} (h : Expansion call V b Φ x m)
    (hg : ∀ s y, ‖g s y‖ ≤ 1) (hr : Tests A j b g r) :
    ‖assigned call V g Φ x m‖ ≤ exp (-(b^8)) + exp (b^58)*r := by
  obtain ⟨N,z,τ,hz,ht,he⟩ := h
  apply (norm_le_norm_sub_add _ _).trans
  apply add_le_add (he g hg)
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hz hr.nn)
  rw [sum_mul]
  exact sum_le_sum fun i _ => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hr _ (ht i)) (norm_nonneg _))

lemma assignment_cost (hb : 100 ≤ b) (hr : 0 ≤ r) :
    exp (8*b^5) * (exp (-(b^8)) + exp (b^58)*r) ≤ exp (-2*b) + exp (b^60)*r := by
  rw [mul_add,← mul_assoc,← exp_add,← exp_add]
  have h : 1 ≤ b := by linarith only [hb]
  apply add_le_add
  · apply exp_monotone
    linarith only [power_step hb (by decide : 5 < 8),
      le_self_pow₀ h (by decide : (5:ℕ) ≠ 0),hb]
  apply mul_le_mul_of_nonneg_right _ hr
  apply exp_monotone
  linarith only [power_step hb (by decide : 58 < 60),
    pow_le_pow_right₀ h (by decide : 5 ≤ 58),one_le_pow₀ h (n:=58)]

theorem reassemble (hb : B p ≤ b) (hp : passes D hj b x)
    (h : ∀ m, Expansion call V b Φ x m)
    (hg : ∀ s y, ‖g s y‖ ≤ 1) (hr : Tests A j b g r) :
    ‖inner call V g Φ x‖ ≤ exp (-2*b) + exp (b^60)*r := by
  let : NeZero (modulus x) := ⟨(modulus_pos hp).ne'⟩
  rw [split_inner]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun m _ => (h m).estimate hg hr).trans
  rw [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card]
  apply le_trans _ (assignment_cost (A.big.trans hb) hr.nn)
  exact mul_le_mul_of_nonneg_right (pattern_count call hb hp)
    (add_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le hr.nn))

end LiftLaw
end DN
end FourTerm
