module

public import FourTermBound.DVCXDensity
public import FourTermBound.DVCXReadout

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX


namespace Readout
variable {R : RealSection O} (W : Readout R M)

lemma regular (hK : Disintegrates R.law R.out R.fiber) :
    Regular M R.law (R.adjusted M W.A) := by
  let _ := R.prob
  intro i hi u hu v hv r hr
  let e : Fixed M := (i,u,v,r)
  let y := O.real i
  let s := radius (B p)
  have hs : 0 < s := exp_pos _
  have he : (fun z => R.adjusted M W.A z i u v r) =
      (fun z => tentKernel s (y - R.out z) * W.F e (y,W.Q z)) := by
    funext z
    rw [W.reads e y z]
    rfl
  rw [he]
  apply (integrable_const (μ:=R.law) (s⁻¹^O.a)).mono'
  · exact (((kernel_continuous s).measurable.comp
      ((measurable_const (a:=y)).sub hK.measurable)).mul ((W.allowed e).1.comp
        ((measurable_const (a:=y)).prodMk W.measurable))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (tentKernel_nonneg hs _)]
  apply (mul_le_of_le_one_right (tentKernel_nonneg hs _) ((W.allowed e).2 _)).trans
  exact mul_le_of_le_one_right (by positivity) (shape_range hs _).2

lemma original_cap (e : Fixed M) (y : Vec O.a) : |W.original e y| ≤ exp (B p^12) := by
  let _ := R.finite y
  have h : ∀ᵐ z ∂R.fiber y, ‖W.F e (y,W.Q z)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact (W.allowed e).2 _
  have hm := norm_integral_le_of_norm_le_const h
  rw [Real.norm_eq_abs,one_mul] at hm
  exact hm.trans (R.mass _)

lemma profile (hK : Disintegrates R.law R.out R.fiber) (e : Fixed M)
    (hl : Lip (W.contrast e) (exp (E p))) :
    Profile W.variation (2*exp (B p^12)) (exp (E p)) (W.contrast e) := by
  let _ := R.prob
  refine ⟨?_,hl,W.F e,W.allowed e,rfl⟩
  intro y
  rw [contrast,two_mul]
  exact (abs_sub _ _).trans (add_le_add (W.original_cap e y)
    (hK.smooth_cap (s:=radius (B p)) (exp_pos _) R.mass (W.allowed e) W.Q y))

end Readout
end DT
end FourTerm
