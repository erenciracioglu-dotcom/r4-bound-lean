module

public import FourTermBound.DVScalarForecast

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

theorem price_nonneg (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n) :
    0 ≤ price A x u v := by
  have hs : 0 < massFactor (DJ.squares A.small.N) :=
    factor_pos fun i => pow_pos ((exp_pos _).trans_le (A.small.size i)) _
  have hl : 0 < massFactor (DJ.squares A.large.N) :=
    factor_pos fun i => pow_pos ((exp_pos _).trans_le (A.large.size i)) _
  unfold price
  split_ifs <;> positivity

lemma read_side (Z : Sheets p w U A.b) (e : Fin Z.n → Fin A.total)
    (he : ∀ i, A.sides (e i) = side (B p) Z.R Z.N i) (i : Fin Z.n) :
    unit Z.R Z.N i * exp (-(b^2)) ≤ (J.V.len (e i):ℝ) := by
  have h₁ := J.fits.length (e i)
  rw [show A.box.H (e i) = side (B p) Z.R Z.N i from he i] at h₁
  have hx := A.big.trans J.room
  have h₂ := (one_le_exp (by linarith only [A.big])).trans
    (side_long A.big Z.size Z.R i)
  have h₃ : exp (-B p)*unit Z.R Z.N i ≤ 2*(side (B p) Z.R Z.N i:ℝ) := by
    unfold side at h₂ ⊢
    linarith only [h₂,Nat.lt_floor_add_one (exp (-B p)*unit Z.R Z.N i)]
  have h₄ : 2*exp (B p-b^2) ≤ exp (-b) := by
    apply (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    nlinarith only [hx,J.room]
  apply le_trans _ h₁
  calc
    _ = (exp (-B p)*unit Z.R Z.N i)*exp (B p-b^2) := by
      rw [mul_comm (exp (-B p)),mul_assoc,← exp_add,sub_eq_add_neg,neg_add_cancel_left]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le).trans
      rw [mul_comm (2:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _)

lemma sheet_mass (Z : Sheets p w U A.b) (e : Fin Z.n → Fin A.total)
    (he : ∀ i, A.sides (e i) = side (B p) Z.R Z.N i)
    (ha : (Z.a:ℝ) ≤ b) (z : Pt Z.a) :
    Z.R.loads (restrict J.V e) (DJ.squares Z.N) z ≤ exp (b^3) := by
  apply Z.R.load_cap _ _ (fun i => pow_pos ((exp_pos _).trans_le (Z.size i)) _)
    (A.big.trans J.room) ha (j:=2)
  intro i
  simpa only [unit_r,restrict,DJ.squares] using J.read_side Z e he (Z.R.r i)

end Segment
end DN
end FourTerm
