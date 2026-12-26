module

public import FourTermBound.DVActualSeries
public import FourTermBound.DVTwists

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

def scale (A : Chart p w U) : Axis A → ℝ :=
  Sum.elim (DJ.squares A.large.N) (DJ.squares A.small.N)
def dual (A : Chart p w U) : Axis A → Pt d := Sum.elim A.large.H A.small.H
def sheetAt (A : Chart p w U) (i : Axis A) (x : Pt I.n) :=
  ∑ k, dual A i k * height A x k

def here (A : Chart p w U) (x : Pt I.n) :=
  ∀ i, |error A x i| ≤ chartWidth (B p) w

lemma scale_eq (i : Axis A) : (factors A V e b).scale i = scale A i := rfl

lemma scale_nn (A : Chart p w U) (i : Axis A) : 0 ≤ scale A i := by
  cases i with
  | inl i => exact sq_nonneg (A.large.N i)
  | inr i => exact sq_nonneg (A.small.N i)

/-- DL (1) for just the needed dual rows. The L1 norm is in units
of the physical chart width and the scale of the corresponding sheet. -/
structure DualBounds (A : Chart p w U) (b : ℝ) : Prop where
  zero : ∀ i, ∀ z, U.W.mem z → rowValue (dual A i) z = 0
  size : ∀ i, (∑ k, |(dual A i k:ℝ)|)*chartWidth (B p) w ≤ scale A i * exp (b^6)

namespace DualBounds
variable (H : DualBounds A b)
include H

include call in
lemma identity (i : Axis A) (x : Pt I.n) :
    (sheetAt A i x:ℝ) = -rowValue (dual A i) (error A x) := by
  have h := H.zero i _ (call.ranked.inside x)
  have h' := H.zero i _ A.center
  simp only [rowValue] at h h'
  simp only [sheetAt,Int.cast_sum,Int.cast_mul,rowValue,error,residual,mul_sub,sum_sub_distrib,
    h,h',height]
  ring

lemma small {z : Vec d} (i : Axis A) (hh : 0 ≤ h)
    (hz : ∀ k, |z k| ≤ chartWidth (B p) w*h) :
    |rowValue (dual A i) z| ≤ scale A i * exp (b^6)*h := by
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul]
  apply (sum_le_sum (s:=univ) fun k _ =>
    mul_le_mul_of_nonneg_left (hz k) (abs_nonneg (dual A i k:ℝ))).trans
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (H.size i) hh

include call in
lemma cap (hx : here A x) (i : Axis A) :
    |(sheetAt A i x:ℝ)| ≤ scale A i * exp (b^6) := by
  rw [H.identity call,abs_neg]
  simpa using H.small i zero_le_one (z:=error A x) (by simpa [here] using hx)

include call in
lemma move (hh : 0 ≤ h)
    (hm : ∀ k, |normalizedError A x k-normalizedError A y k| ≤ h) (i : Axis A) :
    |(sheetAt A i x:ℝ)-sheetAt A i y| ≤ scale A i * exp (b^6)*h := by
  have hv : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
  have he : rowValue (dual A i) (error A x) - rowValue (dual A i) (error A y) =
      rowValue (dual A i) (error A x-error A y) := by
    simp only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [H.identity call,H.identity call,neg_sub_neg,abs_sub_comm,he]
  apply H.small i hh
  intro k
  specialize hm k
  rw [normalizedError,normalizedError,← sub_div,abs_div,abs_of_pos hv,div_le_iff₀ hv,mul_comm h] at hm
  exact hm

end DualBounds
end LiftLaw
end DN
end FourTerm
