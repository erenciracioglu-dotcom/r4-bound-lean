module

public import FourTermBound.DVZeroPrice
public import FourTermBound.DVOmittedRead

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

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

open Cubes Cubes.Count
variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

open LiftLaw.ScalarWeight
variable (call : Call p C δ w t I f U) {r : ℝ}
    {V : Progressions A.total} {W : Table I.n 0 → ℂ}

variable {a₁ a₂ c₁ c₂ t₀ : ℝ} {l₁ l₂ l₃ : ℕ}

structure Controlled (b : ℝ) (l : ℕ) (t x y : ℝ) : Prop where
  first : |x| ≤ exp (b^l)
  second : |y| ≤ exp (b^l)
  variation : |x-y| ≤ exp (b^l)*t

namespace Controlled

lemma preserve (hr : 0 ≤ r) (ha : |a₁| ≤ exp (b^l₁)) :
    Controlled b l₁ r a₁ a₁ :=
  ⟨ha,ha,by rw [sub_self,abs_zero];exact mul_nonneg (exp_pos _).le hr⟩

lemma promote (h₁ : Controlled b l₁ r a₁ a₂) (hb : 100 ≤ b)
    (hr : 0 ≤ r) (hl : l₁ ≤ l₂) : Controlled b l₂ r a₁ a₂ :=
  ⟨h₁.first.trans (increase hb hl),h₁.second.trans (increase hb hl),
    h₁.variation.trans (mul_le_mul_of_nonneg_right (increase hb hl) hr)⟩

lemma times (h₁ : Controlled b l₁ r a₁ a₂) (h₂ : Controlled b l₂ r c₁ c₂)
    (hb : 100 ≤ b) (hr : 0 ≤ r) (h₃ : l₁ < l₃) (h₄ : l₂ < l₃) :
    Controlled b (l₃+1) r (a₁*c₁) (a₂*c₂) := by
  have hh := two_cost hb h₃ h₄
  have hj := hh.trans (increase hb (Nat.le_succ _))
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h₁.first h₂.first (abs_nonneg _) (exp_pos _).le).trans hj
  · rw [abs_mul]
    exact (mul_le_mul h₁.second h₂.second (abs_nonneg _) (exp_pos _).le).trans hj
  rw [show a₁*c₁-a₂*c₂ = a₁*(c₁-c₂)+(a₁-a₂)*c₂ by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul h₁.first h₂.variation (abs_nonneg _) (exp_pos _).le)
    (mul_le_mul h₁.variation h₂.second (abs_nonneg _) (by positivity))).trans
  rw [← mul_assoc,mul_right_comm (exp (b^l₁)) r,← add_mul]
  exact mul_le_mul_of_nonneg_right ((add_le_add hh hh).trans (shift_cost hb (by omega))) hr

end Controlled
end Segment
end DN
end FourTerm
