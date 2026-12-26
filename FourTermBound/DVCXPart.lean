module

public import FourTermBound.DVCXSlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory
namespace CX
variable {m n : ℕ} {C u : ℝ} {i : Fin m} {f g : Vec m → ℝ}

def partD (i : Fin m) (f : Vec m → ℝ) (x : Vec m) := fderiv ℝ f x (basis i)

lemma part_cont (hf : ContDiff ℝ 1 f) (i : Fin m) : Continuous (partD i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma part_line (hf : ContDiff ℝ 1 f) (i : Fin m) (x : Vec m) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (x+t • basis i)) (partD i f (x+t • basis i)) t := by
  have hd : HasDerivAt (fun t : ℝ => x+t • basis i) (basis i) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (basis i)).const_add x
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hd

lemma part_zero (hf : ContDiff ℝ 1 f) (i : Fin m) (x : Vec m) :
    HasDerivAt (fun t : ℝ => f (x+t • basis i)) (partD i f x) 0 := by
  simpa only [zero_smul,add_zero] using part_line hf i x 0

lemma part_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin m) (x : Vec m) :
    partD i (fun y => f y * g y) x = partD i f x*g x + f x*partD i g x := by
  have h := (part_zero (hf.mul hg) i x).unique ((part_zero hf i x).mul (part_zero hg i x))
  simpa only [zero_smul,add_zero] using h

theorem part_integral (hf : ContDiff ℝ 1 f) (hc : ∀ x, |f x| ≤ C) (i : Fin m) :
    |∫ x, partD i f x ∂cubeLaw m| ≤ 2*C := by
  apply cube_bound (part_cont hf i) i
  intro x
  have ht : Continuous (fun t : ℝ => partD i f (x+t • basis i)) :=
    (part_cont hf i).comp (continuous_const.add (continuous_id.smul continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t : ℝ => f (x+t • basis i))
    (fun t _ => part_line hf i x t) (ht.intervalIntegrable _ _)]
  apply (abs_sub _ _).trans
  rw [two_mul]
  exact add_le_add (hc _) (hc _)

def AlongControl (f : Vec m → ℝ) (n : ℕ) :=
  ∀ (i : Fin m) (x : Vec m), RootControl (fun t : ℝ => partD i f (x+t • basis i)) n

theorem AlongControl.cube (hr : AlongControl f n) (hf : ContDiff ℝ 1 f)
    (hc : ∀ x, |f x| ≤ C) (i : Fin m) :
    (∫ x, |partD i f x| ∂cubeLaw m) ≤ 2*C*2^n := by
  apply (le_abs_self _).trans
  apply cube_bound (part_cont hf i).abs i
  intro x
  have ht : Continuous (fun t : ℝ => partD i f (x+t • basis i)) :=
    (part_cont hf i).comp (continuous_const.add (continuous_id.smul continuous_const))
  apply (abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _))).le.trans
  exact (hr i x).variation (part_line hf i x) ht (fun _ => hc _) zero_le_one

end CX
end FourTerm
