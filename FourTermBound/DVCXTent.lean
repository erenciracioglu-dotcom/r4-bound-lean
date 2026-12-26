module

public import FourTermBound.DVCXKernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory
namespace CX
variable {a b m : ℕ} {L C : ℝ}

open Smoothing intervalIntegral
variable {s : ℝ}

lemma continuous_tent (s : ℝ) : Continuous (tent s) :=
  continuous_const.max (continuous_const.sub (continuous_id.abs.div_const s))

lemma integral_tent (hs : 0 < s) : (∫ x : ℝ, tent s x) = s := by
  have h0 : -s ≤ 0 := neg_nonpos.mpr hs.le
  have h1 : ∀ x ∉ Set.Ioc (-s) s, tent s x = 0 := by
    intro x hx
    apply tent_off hs
    by_contra! h
    exact hx ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  have hm := continuous_tent s
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    ← integral_of_le (h0.trans hs.le),← integral_add_adjacent_intervals
      (hm.intervalIntegrable (-s) 0) (hm.intervalIntegrable 0 s)]
  have ha : Set.EqOn (tent s) (fun x => 1+x/s) (Set.uIcc (-s) 0) := by
    rw [Set.uIcc_of_le h0]
    intro x hx
    rw [tent,abs_of_nonpos hx.2,neg_div,sub_neg_eq_add,max_eq_right]
    have hl : -1 ≤ x/s := (le_div_iff₀ hs).mpr (by simpa using hx.1)
    linarith only [hl]
  have hb : Set.EqOn (tent s) (fun x => 1-x/s) (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le hs.le]
    intro x hx
    rw [tent,abs_of_nonneg hx.1,max_eq_right]
    exact sub_nonneg.mpr ((div_le_one hs).mpr hx.2)
  rw [intervalIntegral.integral_congr ha,intervalIntegral.integral_congr hb,
    intervalIntegral.integral_add (f:=fun _ => (1:ℝ)) (g:=fun x => x/s) (continuous_const.intervalIntegrable _ _)
      ((continuous_id.div_const s).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f:=fun _ => (1:ℝ)) (g:=fun x => x/s) (continuous_const.intervalIntegrable _ _)
      ((continuous_id.div_const s).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const,
    intervalIntegral.integral_div,intervalIntegral.integral_div,integral_id,integral_id]
  simp only [smul_eq_mul]
  field_simp
  ring

lemma expected_tent (hs : 0 < s) : (∫ y : Vec a, tentKernel s y) = 1 := by
  have h := integral_fintype_prod_volume_eq_prod (E:=fun _ : Fin a => ℝ) (fun _ => tent s)
  simp only [integral_tent hs,prod_const,card_univ,Fintype.card_fin] at h
  unfold tentKernel shape
  rw [MeasureTheory.integral_const_mul,h,← mul_pow,inv_mul_cancel₀ hs.ne',one_pow]

lemma kernel_continuous (s : ℝ) : Continuous (tentKernel (a:=a) s) := by
  have h (i : Fin a) : Continuous (fun y : Vec a => tent s (y i)) :=
    (continuous_tent s).comp' (continuous_apply (A:=fun _ : Fin a => ℝ) i)
  have hc := continuous_finsetProd (f:=fun (i : Fin a) (y : Vec a) => tent s (y i))
    univ (fun i _ => h i)
  exact (continuous_const (y:=s⁻¹^a)).mul hc

lemma kernel_support (hs : 0 < s) {v : Vec a} (h : tentKernel s v ≠ 0) (i : Fin a) :
    |v i| ≤ s := by
  by_contra! h'
  exact h (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (tent_off hs h'.le)))

end CX
end FourTerm
