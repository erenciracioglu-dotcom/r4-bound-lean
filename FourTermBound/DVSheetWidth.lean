module

public import FourTermBound.DVSheetIndependent
public import FourTermBound.DVDNRange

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

namespace Sheet

lemma time_lower (call : Call p C δ w t I f U) : 1000 ≤ (T p:ℝ) := by
  rw [← time_eq]
  linarith only [call.high_P,add_one_le_exp (P p)]

lemma wide (call : Call p C δ w t I f U) {S : ℝ} (hs : (T p:ℝ)^1000 < S) :
    (T p:ℝ)^900 ≤ sigma p*S/(T p:ℝ)^2 := by
  have ht := time_lower call
  have hu : 1 ≤ (T p:ℝ) := by linarith only [ht]
  have he : E p ≤ P p :=
    (le_self_pow₀ (by linarith only [dm_long call.forecast.large]) (by decide : (2:ℕ) ≠ 0)).trans
      call.late.size.1
  have hz : 1/(T p:ℝ) ≤ sigma p := by
    rw [← time_eq,one_div,← exp_neg,sigma,exp_le_exp]
    exact neg_le_neg he
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul hz hs.le (by positivity) (exp_pos _).le)
  rw [← pow_add,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_succ]
  exact pow_le_pow_right₀ hu (by decide)

lemma cost_small {m t : ℕ} (ht : 1000 ≤ (t:ℝ)) (hm : m ≤ t) :
    (m:ℝ)*(m*m) * cost t ≤ 1/(2*(t:ℝ)) := by
  have ht' : 0 < (t:ℝ) := by linarith only [ht]
  have h : (m:ℝ) ≤ t := by exact_mod_cast hm
  rw [cost,le_div_iff₀ (by positivity),← mul_div_assoc,div_mul_eq_mul_div,div_le_one (by positivity)]
  calc
    _ = (m:ℝ)^3*(24*(t:ℝ)^2) := by ring
    _ ≤ (t:ℝ)^3*((t:ℝ)*(t:ℝ)^2) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h _)
        (mul_le_mul_of_nonneg_right (by linarith only [ht]) (by positivity))
        (by positivity) (by positivity)
    _ = (t:ℝ)^6 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith only [ht]) (by decide)

lemma total_cost (A : Chart p w U) (call : Call p C δ w t I f U) :
    (A.a:ℝ)*((rank p:ℝ)*width p) * cost (T p) ≤ 1/(2*(T p:ℝ)) := by
  obtain ⟨hr,_,ha⟩ := free_bounds call
  have he : A.a ≤ width p := by have := A.outputs;omega
  have hh : width p ≤ A.total := by
    rw [A.vars_eq,vars,width];omega
  have hn : (A.total:ℝ) ≤ B p := A.parameters.dim call
  have ht : (width p:ℝ) ≤ T p := by
    rw [← time_eq]
    linarith only [hn,(Nat.cast_le.mpr hh : (width p:ℝ) ≤ A.total),call.B_P,add_one_le_exp (P p)]
  apply le_trans _ (cost_small (time_lower call) (Nat.cast_le.mp ht))
  apply mul_le_mul_of_nonneg_right _ (by unfold cost;positivity)
  exact mul_le_mul (Nat.cast_le.mpr he)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)) (by positivity) (by positivity)

end Sheet
end DN
end FourTerm
