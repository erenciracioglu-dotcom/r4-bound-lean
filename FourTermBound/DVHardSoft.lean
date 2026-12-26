module

public import FourTermBound.DVRampCost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
attribute [local irreducible] B P T rank
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}


lemma fade_error {x a b m t : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hx : |x| ≤ m)
    (ht : 0 ≤ t) (hm : |x-b| ≤ t) : |x - a*b| ≤ (1-a)*m+t := by
  rw [show x-a*b = (1-a)*x + a*(x-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha.2),abs_of_nonneg ha.1]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha.2))
    ((mul_le_mul_of_nonneg_left hm ha.1).trans (mul_le_of_le_one_left ht ha.2))

lemma Walls.edge_error (A : Walls I.n (B p)) (hx : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p)
    {i : Pt I.n} (ha : S.active i) {a b t : ℝ} (ht : 0 ≤ t)
    (h : A.valid (normalized I i) → |a| ≤ exp (B p^12) ∧ |a-b| ≤ t) :
    |(if A.valid (normalized I i) then a else 0) - (A.ramp hx hn).val (normalized I i)*b| ≤
      exp (B p^12)*A.zone S i+t := by
  by_cases hv : A.valid (normalized I i)
  · rw [ite_eq_left hv]
    apply (fade_error ((A.ramp hx hn).cap _) (h hv).1 ht (h hv).2).trans
    rw [mul_comm (1-_)]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    by_cases he : A.edge (normalized I i)
    · have hh : A.zone S i = 1 := ite_eq_left ⟨ha,he⟩
      rw [hh]
      exact sub_le_self _ ((A.ramp hx hn).cap _).1
    rw [A.ramp_one hx hn hv he,sub_self]
    exact indicator_nonneg _
  rw [ite_eq_right hv,A.ramp_zero hx hn hv,zero_mul,sub_zero,abs_zero]
  exact add_nonneg (mul_nonneg (exp_pos _).le (indicator_nonneg _)) ht

lemma Walls.close_at (A : Walls I.n (B p)) (hx : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p)
    {i : Pt I.n} (ha : S.active i) {a b det : ℝ} {D : Pt I.n → ℝ} (ht : 0 ≤ D i)
    (hd : 0 ≤ det ∧ det ≤ exp (B p^13))
    (h : A.valid (normalized I i) → |a| ≤ exp (B p^12) ∧ |a-b| ≤ D i) :
    cutoff (S.localArg i) *
      |det * (if A.valid (normalized I i) then a else 0) -
        det * (A.ramp hx hn).val (normalized I i) * b| ≤ wallError S A D i := by
  rw [mul_assoc det,← mul_sub,abs_mul,abs_of_nonneg hd.1,mul_left_comm,wallError]
  apply mul_le_mul hd.2 _ (mul_nonneg (cutoff_cap _).1 (abs_nonneg _)) (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (A.edge_error hx hn ha ht h) (cutoff_cap _).1).trans
  rw [mul_add]
  exact add_le_add (mul_le_of_le_one_left
    (mul_nonneg (exp_pos _).le (indicator_nonneg _)) (cutoff_cap _).2) le_rfl

end DT
end FourTerm
