module

public import FourTermBound.DVReadPolar

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
variable {κ : Type} [Fintype κ] [DecidableEq κ] {I : Box} {b : ℝ}
  {S : Fin I.n → κ → Finset ℤ}
variable {k : ℝ} {d D : ℕ} {U : Fiber I d} {r : Pt d} {a c : κ → ℤ}
variable {F : Panel I.n κ → ℂ}

open DK Grid
variable {o : κ} {R : κ → κ → Pt d}
variable {w : κ → ℤ} {Z : κ → κ → Vec d}

def unitAt (s : κ) (t : κ) : ℤ := if t = s then 1 else 0
def vanishAt (o : κ) (w : κ → ℤ) (s t : κ) : ℤ := unitAt s t - w s * unitAt o t

lemma dot_vanish (s : κ) (hw : w o = 1 ∨ w = 0) : dotInt (vanishAt o w s) w = 0 := by
  rcases hw with h|h
  · simp [dotInt,vanishAt,unitAt,sub_mul,ite_mul,mul_ite,sum_sub_distrib,h]
  simp [dotInt,h]

lemma unit_contract (R : κ → κ → Pt d) (s t : κ) :
    contract R (unitAt s) (unitAt t) = R s t + R t s := by
  funext j
  simp [contract,unitAt,ite_mul,mul_ite,add_mul,sum_add_distrib]

lemma vanish_contract (R : κ → κ → Pt d) (o : κ) (w : κ → ℤ) (s t : κ) (j : Fin d) :
    contract R (vanishAt o w s) (unitAt t) j =
      contract R (unitAt s) (unitAt t) j - w s * contract R (unitAt o) (unitAt t) j := by
  simp only [contract,vanishAt,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

lemma row_vanish (R : κ → κ → Pt d) (o : κ) (w : κ → ℤ) (s t : κ) (z : Vec d) :
    rowValue (contract R (vanishAt o w s) (unitAt t)) z =
      rowValue (R s t+R t s) z - w s * rowValue (R o t+R t o) z := by
  simp only [rowValue,vanish_contract,unit_contract,Int.cast_sub,Int.cast_mul,
    sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]

omit [DecidableEq κ] in
lemma pair_symm (R : κ → κ → Pt d) (hz : ∀ s t, Z s t = Z t s) :
    ∑ s, ∑ t, rowValue (R s t+R t s) (Z s t) = 2 * pair R Z := by
  have he (s t : κ) : rowValue (R s t+R t s) (Z s t) =
      rowValue (R s t) (Z s t) + rowValue (R t s) (Z t s) := by
    rw [← hz s t]
    simp only [rowValue,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]
  simp only [he,sum_add_distrib,two_mul,pair]
  congr 1
  rw [sum_comm]

omit [DecidableEq κ] in
lemma read_zero (hr : readAt Z w = 0) (r : Pt d) :
    ∑ s, ∑ t, (w s:ℝ)*w t*rowValue r (Z s t) = 0 := by
  have hx : rowValue r (readAt Z w) = 0 := by rw [hr]; simp [rowValue]
  rw [← hx]
  simp only [readAt,rowValue,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem factor (R : κ → κ → Pt d) (o : κ) (hW : ∀ s t, U.W.mem (Z s t))
    (hz : ∀ s t, Z s t = Z t s) (hr : readAt Z w = 0)
    (he : pair R Z ≠ 0) :
    ∃ s t : κ, ∃ z, U.W.mem z ∧ rowValue (contract R (vanishAt o w s) (unitAt t)) z ≠ 0 := by
  by_contra! h
  have ht (s t : κ) (z : Vec d) (h₁ : U.W.mem z) : rowValue (R s t+R t s) z =
      (w s:ℝ) * rowValue (R o t+R t o) z := by
    apply sub_eq_zero.mp
    rw [← row_vanish]
    exact h s t z h₁
  have eq (s t : κ) : rowValue (R s t+R t s) (Z s t) =
      (w s:ℝ)*w t*rowValue (R o o + R o o) (Z s t) := by
    rw [ht s t _ (hW s t),add_comm (R o t),ht t o _ (hW s t),mul_assoc]
  have hh := pair_symm R hz
  simp_rw [eq] at hh
  rw [read_zero hr] at hh
  apply he
  linarith only [hh]

end DM
end FourTerm
