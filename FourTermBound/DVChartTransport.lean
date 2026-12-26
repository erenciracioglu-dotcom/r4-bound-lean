module

public import FourTermBound.DVPacketIntegral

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
variable (a' : Axis A → ℤ) (v : Vec d)

variable (R : Pt A.a → Vec A.a → ℝ)

variable (hd : H.Rows) (ha : H.Aligned) {v v' : Vec d}

variable {F : Pt I.n → Vec I.n → Pt A.a → Vec A.a → ℝ}

variable {a'} (hf : H.SectionTest q a' F)
  (x : Pt I.n) (Y₁ : Vec I.n) (u₁ : Pt A.a)


open CX DM.Joint

include call hd ha hf

/-- Chart integration for a signed test at a fixed actual output.
The label restrictions are exact in the packet. -/
theorem transport (hp : 0 < q) (hs : (q:ℝ) ≤ exp (P p)) :
    |siteAvg U (H.observed a' F) (-A.b) - independentMean q (exactMean A q F)| ≤ exp (-P p) := by
  let := Reindex.mixture_prob γ (DQ.cube_nonempty A.a hp)
  have hz : U.W.mem (-A.b) := by
    intro i
    have h := A.center i
    simp only [rowValue,Pi.neg_apply,mul_neg,sum_neg_distrib] at h ⊢
    rw [h,neg_zero]
  have hi := H.packet_integral call hd ha hf hp hs
  have hl : 100 ≤ P p := by linarith only [call.high_P]
  have hu : 1 ≤ P p := by linarith only [hl]
  have he := prepared call hp (hs.trans (exp_monotone
    (le_self_pow₀ hu (by decide : (6:ℕ) ≠ 0)))) (H.observed_joint call hd ha hf) hi hz
  apply (abs_sub_le _ _ _).trans ((add_le_add he (H.mesh_cost call hd ha hf hp hs)).trans _)
  have hc : (4:ℝ)^A.a ≤ exp (4*P p) := by
    apply (pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 4] :
      (4:ℝ) ≤ exp 4) A.a).trans
    rw [← exp_nat_mul,exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr A.outputs).trans
      (call.capacity.trans call.B_P)) (by norm_num)
  have h₁ : exp (-(P p^15)) ≤ exp (-(2*P p)) := by
    rw [exp_le_exp]
    have ht := power_step hl (by decide : 1 < 15)
    rw [pow_one] at ht
    linarith only [hl,ht]
  have h₂ : exp (P p) * exp (-(900*P p)) * 4^A.a ≤ exp (-(2*P p)) := by
    apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hl]
  apply (add_le_add h₁ h₂).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (by linarith only [hl,add_one_le_exp (P p)] :
    2 ≤ exp (P p)) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith
end CoordinateData
end Presentation
end LiftLaw
end DN

end FourTerm
