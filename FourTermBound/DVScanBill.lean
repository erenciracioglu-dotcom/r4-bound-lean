module

public import FourTermBound.DVScanHybrid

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
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

variable {β : Type} [Fintype β]

namespace Presentation
variable {J : Presentation A γ (Tickets A β)}

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

open CoeffRow Cover
variable {a₀ : Axis A → ℤ} {x₀ : Pt I.n} {m₀' : Pt A.a}

open Geometry
variable (hc : H.Columns) (hd : H.Rows) (ha : H.Aligned)

lemma coefficient_fee (h : 100 ≤ b) (hn : (d:ℝ) ≤ b) (hb : B p ≤ b) :
    (1+2*(d:ℝ))*(10*B p) ≤ exp (b^5) ∧
    (1+2*(d:ℝ))*(4*B p^2) ≤ exp (b^5) := by
  have hl : 0 ≤ b := by linarith only [h]
  have ht : 0 ≤ B p := by rw [B];positivity
  have h₁ : 1+2*(d:ℝ) ≤ 3*b := by linarith only [h,hn]
  have h₂ : B p ≤ b^2 := hb.trans (le_self_pow₀ (by linarith only [h]) (by decide))
  have h₃ : 4*B p^2 ≤ 10*b^2 := by
    linarith only [pow_le_pow_left₀ ht hb 2,sq_nonneg b]
  have hm : 3*b*(10*b^2) ≤ exp (b^5) := by
    linarith only [show 3*b*(10*b^2) = 30*b^3 by ring,
      power_step h (by decide : 3 < 5),pow_nonneg hl 3,add_one_le_exp (b^5)]
  exact ⟨(mul_le_mul h₁ (by linarith only [h₂]) (by positivity) (by positivity)).trans hm,
    (mul_le_mul h₁ h₃ (by positivity) (by positivity)).trans hm⟩

lemma clean_fee (h : 100 ≤ b) (hn : (d:ℝ) ≤ b) (hb : B p ≤ b) (he : b^40002 ≤ E p) :
    fee p d (b^20000) ≤ exp (E p) ∧
    exp (b^20000)*((1+2*d)*(4*B p^2*sigma p)) + sigma p ≤ exp (-(b^40001)) := by
  have h₀ : 1 ≤ b := by linarith only [h]
  have hc := coefficient_fee h hn hb
  have h₁ : b^20000+b^5 ≤ b^20001 := by
    linarith only [power_step h (by decide : 20000 < 20001),
      pow_le_pow_right₀ h₀ (by decide : 5 ≤ 20000),one_le_pow₀ h₀ (n:=20000)]
  have hh : b^20001 ≤ E p := (pow_le_pow_right₀ h₀ (by decide : 20001 ≤ 40002)).trans he
  constructor
  · apply (mul_le_mul_of_nonneg_left hc.1 (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_monotone (h₁.trans hh)
  rw [← mul_assoc (1+_),← mul_assoc,← add_one_mul,sigma]
  have hu : exp (b^20000)*((1+2*d)*(4*B p^2)) + 1 ≤ exp (b^20002) := by
    have hu : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have ha := one_le_pow₀ h₀ (n:=20001)
    apply (add_le_add (mul_le_mul_of_nonneg_left hc.2 (exp_pos _).le)
      (one_le_exp (by linarith only [ha] : 0 ≤ b^20001))).trans
    rw [← exp_add]
    apply (add_le_add (exp_monotone h₁) le_rfl).trans
    rw [← two_mul]
    apply (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [ha,power_step h (by decide : 20001 < 20002)]
  apply (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [he,power_step h (by decide : 40001 < 40002),
    pow_le_pow_right₀ h₀ (by decide : 20002 ≤ 40001),one_le_pow₀ h₀ (n:=40001)]

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
