module

public import FourTermBound.DVLocalPair
public import FourTermBound.DVForecastCost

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

variable {x' y' : Pt I.n}

lemma rewrite_base (hx : x' ∈ I.sites) (hh : here A x') :
    base A x' = massFactor A.N * cutoff (normalizedError A x') *
      exactMask A.N A.e 0 (normalizedError A x') := by
  have he (i : Fin A.o) :
      A.e i (normalizedError A x') =
        (linear A.O (LiftLaw.height A x') i:ℝ) / A.N i :=
    omitted_value hx hh i
  rw [base,exactMask_value _ _ _ (fun i => (A.omitted i).1) he]
  by_cases h₀ : linear A.O (LiftLaw.height A x') = 0
  · simp [h₀,hh]
  simp [h₀,Ne.symm h₀]

lemma unit_control {k : ℕ} {x y : ℝ} (hl : 100 ≤ b)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hm : |x-y| ≤ exp (b^k)*r) :
    Controlled b k r x y := by
  have he := one_le_exp (pow_nonneg (by linarith only [hl] : 0 ≤ b) k)
  exact ⟨(abs_of_nonneg hx.1).trans_le (hx.2.trans he),
    (abs_of_nonneg hy.1).trans_le (hy.2.trans he),hm⟩

include call in
lemma omit_control (hb : B p ≤ b) (hr : 0 ≤ r)
    (he : ∀ i, |normalizedError A x' i-normalizedError A y' i| ≤ r) :
    Controlled b 13 r (exactMask A.N A.e 0 (normalizedError A x'))
      (exactMask A.N A.e 0 (normalizedError A y')) := by
  have hl := A.big.trans hb
  have ho : (A.o:ℝ) ≤ exp (b^1) := by
    have hh : A.o ≤ d := by have := A.dims;omega
    rw [pow_one]
    exact ((Nat.cast_le.mpr hh).trans (call.capacity.trans hb)).trans
      (by linarith only [add_one_le_exp b])
  have hm (i : Fin A.o) : Lip (fun z => A.N i * A.e i z) (exp (b^11)) := by
    intro y z t ht hv
    rw [← mul_sub,abs_mul,abs_of_pos (A.omitted i).1]
    apply (mul_le_mul (omitted_unit hb i) (A.lip i _ _ _ ht hv)
      (abs_nonneg _) (exp_pos _).le).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ht
    apply le_trans _ (two_cost hl (by decide : 2 < 11) (by decide : 10 < 11))
    exact mul_le_mul_of_nonneg_left
      (exp_monotone (pow_le_pow_left₀ (by linarith only [A.big]) hb 10)) (exp_pos _).le
  have ht : Lip (exactMask A.N A.e 0) (A.o*exp (b^11)) := by
    simpa only [div_one,exactMask] using kernel_lip (fun _ => 1) 0 zero_lt_one hm
  apply unit_control hl (exactMask_cap _ _ _ _) (exactMask_cap _ _ _ _)
  exact (ht _ _ _ hr he).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right ho (exp_pos _).le).trans
      (two_cost hl (by decide) (by decide))) hr)

end Segment
end DN
end FourTerm
