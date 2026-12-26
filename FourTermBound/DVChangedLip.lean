module

public import FourTermBound.DVShiftPrice
public import FourTermBound.DVChangeCost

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

def adjustedAt (e : Fixed M) (y : Vec O.a) (z : Vec R.ℓ) :=
  tentKernel (radius (B p)) (y - R.out z) * W.F e (y,W.Q z)

lemma adjustedAt_finite (hK : Disintegrates R.law R.out R.fiber)
    (e : Fixed M) (y : Vec O.a) : Integrable (W.adjustedAt e y) R.law := by
  let _ := R.prob
  have hs : 0 < radius (B p) := exp_pos _
  apply (integrable_const (μ:=R.law) ((radius (B p))⁻¹^O.a)).mono'
  · exact (((kernel_continuous _).measurable.comp
      ((measurable_const (a:=y)).sub hK.measurable)).mul ((W.allowed e).1.comp
        ((measurable_const (a:=y)).prodMk W.measurable))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [adjustedAt,Real.norm_eq_abs,abs_mul,abs_of_nonneg (tentKernel_nonneg hs _)]
  apply (mul_le_of_le_one_right (tentKernel_nonneg hs _) ((W.allowed e).2 _)).trans
  exact mul_le_of_le_one_right (by positivity) (shape_range hs _).2

lemma adjustedAt_lip (ha : ∀ i j, |W.A i j| ≤ reserveLip p)
    (e : Fixed M) (z : Vec R.ℓ) :
    Lip (fun y => W.adjustedAt e y z) (smoothPrice (B p) (reserveLip p) O.a) := by
  have hs : 0 < radius (B p) := exp_pos _
  have hshape : Lip (fun y => shape (radius (B p)) (y-R.out z)) (O.a*(1/radius (B p))) := by
    apply lip_shape (E:=fun i y => y i) _ hs
    intro i x y r _ h
    simpa only [one_mul] using h i
  have hf : Lip (fun y => W.F e (y,W.Q z)) (exp (B p)*(O.a*reserveLip p)) := by
    have he : (fun y => W.F e (y,W.Q z)) =
        fun y => R.sample M e z (mat W.A (y-R.out z)) := funext fun y => W.reads e y z
    rw [he]
    exact R.shifted_lip M e z (exp_pos _).le W.A ha
  have hc (y : Vec O.a) : 0 ≤ W.F e (y,W.Q z) ∧ W.F e (y,W.Q z) ≤ 1 := by
    rw [W.reads e _ _]
    exact S.F.cap _ _
  have h := hshape.mul hf (fun _ => shape_range hs _) hc
  intro x y r hr he
  dsimp only [adjustedAt,tentKernel,smoothPrice]
  rw [mul_assoc,mul_assoc _ _ (W.F e (y,W.Q z)),← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (radius (B p))⁻¹^O.a),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x y _ hr he) (by positivity)

lemma changed_lip (hK : Disintegrates R.law R.out R.fiber)
    (hx : 100 ≤ B p) (hd : (O.a:ℝ) ≤ B p) (ha : ∀ i j, |W.A i j| ≤ reserveLip p)
    (e : Fixed M) : Lip (W.changed e) (reserveLip p^20) := by
  let _ := R.prob
  exact (lip_integral (W.adjustedAt_finite hK e) (W.adjustedAt_lip ha e)).increase
    ((priceBounds hx).change_bound hd)

end Readout
end DT
end FourTerm
