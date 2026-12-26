module

public import FourTermBound.DVWallPrice
public import FourTermBound.DVDSJac

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory DT CX
attribute [local irreducible] K E B P T rank
namespace DS

variable {n : ℕ} {b : ℝ}

namespace Plane
variable {V : Plane n}


open Filter
open Smoothing

open scoped ENNReal

def taper (b : ℝ) (x : Vec n) :=
  (∏ i, clip (exp (b^30)*x i)) * (∏ i, clip (exp (b^30)*(1-x i)))

lemma taper_cont : Continuous (taper (n:=n) b) := by
  unfold taper clip
  fun_prop

lemma taper_cap (x : Vec n) : 0 ≤ taper b x ∧ taper b x ≤ 1 := by
  unfold taper
  have h0 (g : Fin n → ℝ) : 0 ≤ ∏ i, clip (g i) :=
    prod_nonneg fun i _ => (clip_cap _).1
  have h1 (g : Fin n → ℝ) : ∏ i, clip (g i) ≤ 1 :=
    by simpa only [prod_const_one] using
      Smoothing.prod_mono univ (fun i => clip (g i)) (fun _ => 1)
        (fun i => (clip_cap _).1) (fun i => (clip_cap _).2)
  exact ⟨mul_nonneg (h0 _) (h0 _),(mul_le_of_le_one_right (h0 _) (h1 _)).trans (h1 _)⟩

lemma taper_int : Integrable (taper b) (cubeLaw n) := by
  apply (integrable_const (1:ℝ)).mono' taper_cont.measurable.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (taper_cap _).1]
  exact (taper_cap _).2

def core (n : ℕ) (b : ℝ) :=
  Set.Icc (fun _ : Fin n => exp (-(b^30))) (fun _ => 1-exp (-(b^30)))

lemma core_one {x : Vec n} (hx : x ∈ core n b) : taper b x = 1 := by
  have hh (t : ℝ) (ht : exp (-(b^30)) ≤ t) : clip (exp (b^30)*t) = 1 := by
    apply clip_one
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
    rw [← exp_add,add_neg_cancel,exp_zero]
  have h₁ (i : Fin n) := hh (x i) (hx.1 i)
  have h₂ (i : Fin n) := hh (1-x i) (le_sub_comm.mp (hx.2 i))
  simp [taper,h₁,h₂]

lemma core_volume (hb : 100 ≤ b) :
    (cubeLaw n).real (core n b) = (1-2*exp (-(b^30)))^n := by
  have hd : 0 ≤ 1-2*exp (-(b^30)) := by
    rw [exp_neg,← div_eq_mul_inv,sub_nonneg,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (b^30),hb,le_self_pow₀
      (show 1 ≤ b by linarith only [hb]) (by decide : (30:ℕ) ≠ 0)]
  have hs : core n b ⊆ Set.Icc (0:Vec n) 1 :=
    fun _ h => ⟨fun i => (exp_pos _).le.trans (h.1 i),
      fun i => (h.2 i).trans (sub_le_self _ (exp_pos _).le)⟩
  rw [measureReal_def,cubeLaw,Measure.restrict_apply (show MeasurableSet (core n b) from
    measurableSet_Icc),Set.inter_eq_self_of_subset_left hs,core,Real.volume_Icc_pi]
  simp [show 1-exp (-(b^30))-exp (-(b^30)) = 1-2*exp (-(b^30)) by ring,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hd]

lemma taper_loss (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b) :
    (∫ x, (1-taper b x) ∂cubeLaw n) ≤ exp (-(b^29)) := by
  have hm : MeasurableSet (core n b) := measurableSet_Icc
  have hi := (integrable_const (μ:=cubeLaw n) (1:ℝ)).indicator hm
  have hv : (cubeLaw n).real (core n b) ≤ ∫ x, taper b x ∂cubeLaw n := by
    rw [← integral_indicator_one hm]
    apply integral_mono hi taper_int
    intro x
    by_cases hx : x ∈ core n b
    · simp [hx,core_one hx]
    rw [Set.indicator_of_notMem hx]
    exact (taper_cap x).1
  rw [core_volume hb] at hv
  rw [integral_sub (integrable_const _) taper_int,integral_const]
  simp only [probReal_univ,one_smul]
  let r := exp (-(b^30))
  have hr : 0 ≤ r := (exp_pos _).le
  have hr' : r ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h₁ := one_add_mul_le_pow (show -2 ≤ -(2*r) by linarith only [hr']) n
  rw [← sub_eq_add_neg] at h₁
  apply le_trans _ (Strip.aggregate hb)
  change 1 - _ ≤ 2*b*((8*b+1)*r)
  change (1-2*r)^n ≤ _ at hv
  have h₂ := mul_le_mul_of_nonneg_right hn hr
  nlinarith only [hv,h₁,h₂,mul_nonneg (sq_nonneg b) hr]

end Plane
end DS
end FourTerm
