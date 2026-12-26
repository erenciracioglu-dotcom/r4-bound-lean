module

public import FourTermBound.DVLocalSheet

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

structure SectionTest (q : ℕ) (a' : Axis A → ℤ)
    (F : Pt I.n → Vec I.n → Pt A.a → Vec A.a → ℝ) : Prop where
  fiber : ∀ x Y, Reindex.Test q A.a (exp (P p)) (F x Y)
  small : ∀ x Y, H.Narrow a' (F x Y)
  move : ∀ x x' Y Y' r, Matches q x x' → 0 ≤ r → (∀ i, |Y i-Y' i| ≤ r) →
    ∀ m z, |F x Y m z - F x' Y' m z| ≤ exp (P p) * r

def observed (a' : Axis A → ℤ) (F : Pt I.n → Vec I.n → Pt A.a → Vec A.a → ℝ)
    (x : Pt I.n) (Y : Vec I.n) (v : Vec d) :=
  H.packet (F x Y) a' v

variable {a'} (hf : H.SectionTest q a' F)
include call

include H in
lemma packet_cost :
    |A.μ⁻¹ * Lottery.discreteScale A| ≤ exp (2000*P p^2) := by
  have hp := (exp_pos _).trans_le A.mass
  have hm : A.μ⁻¹ ≤ exp (P p/2) := by
    apply (inv_anti₀ (exp_pos _) A.mass).trans
    rw [neg_div,exp_neg,inv_inv]
  rw [abs_of_nonneg (mul_nonneg (inv_pos.mpr hp).le (discrete_scale A))]
  apply (mul_le_mul hm (H.scale_cap call) (discrete_scale A) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  nlinarith only [call.high_P]

include hf

lemma observed_cap (x : Pt I.n) (Y : Vec I.n) (v : Vec d) :
    |H.observed a' F x Y v| ≤ exp (P p^3) := by
  unfold observed packet
  split
  · rw [abs_mul]
    apply (mul_le_mul (H.packet_cost call) ((hf.fiber x Y).cap _ _) (abs_nonneg _)
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (very_large call) (sq_nonneg (P p)),call.high_P,
      le_self_pow₀ (by linarith only [call.high_P] : 1 ≤ P p) (by decide : (2:ℕ) ≠ 0)]
  rw [abs_zero]
  exact (exp_pos _).le

omit hf in
lemma packet_diff_price (hr : 0 ≤ r) :
    exp (2000*P p^2)*(exp (P p) * (exp (10*P p)*r) + exp (P p)*r) ≤ exp (P p^3)*r := by
  have hi : 1 ≤ exp (10*P p) := one_le_exp (by linarith only [call.high_P])
  have hh := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr hi) (exp_pos (P p)).le
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (exp_pos _).le).trans
  rw [← two_mul,← mul_assoc,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
      (exp_pos _).le) (exp_pos _).le) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (very_large call) (sq_nonneg (P p)),call.high_P,
    le_self_pow₀ (by linarith only [call.high_P] : 1 ≤ P p) (by decide : (2:ℕ) ≠ 0)]
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
