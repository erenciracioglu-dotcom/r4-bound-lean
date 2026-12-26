module

public import FourTermBound.DVOutputSubmass
public import FourTermBound.DVPhysicalPivot
public import FourTermBound.DVScalarForecast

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

variable (x : Pt I.n)
abbrev Insert (A : Chart p w U) := Vec 32 → Vec (rest p A.a) → ℝ
variable {G : Insert A}

structure Valid (G : Insert A) : Prop where
  meas : Measurable (Function.uncurry G)
  bound : ∀ e t, |G e t| ≤ 2

def vol := J.primary.content * J.extra.content * J.paired.content

def realTarget (A : Chart p w U) (x : Pt I.n) := mat A.row (normalizedError A x)
def lawAt := R.D.measureAt J.paired h J.room (realTarget A x)

def inner (G : Insert A) (e : Vec 32) :=
  ∫ t, G e (J.paired.param t) ∂J.lawAt R h x

def sections (G : Insert A) (e : Vec 32) :=
  if UnitBox ((J.plane R).solve (normalized I x) e) then
    J.inner R h x G (J.extra.param e) else 0

def lineRead (G : Insert A) (e : Vec 32) := (J.plane R).jac * J.sections R h x G e

def read (G : Insert A) := ∫ e, J.lineRead R h x G e ∂cubeLaw 32

def domain := R.R.frame.allowed J.primary J.extra (normalized I x)

def physical (G : Insert A) :=
  (J.domain R x).indicator (fun e => R.R.frame.unscaled.jac *
    R.D.insertAt J.paired h J.room (G e) (realTarget A x))

lemma vol_pos : 0 < J.vol :=
  mul_pos (mul_pos J.primary.content_pos J.extra.content_pos) J.paired.content_pos

lemma law_finite : IsFiniteMeasure (J.lawAt R h x) := R.D.is_finite _ _ _ _

lemma inner_int (hg : Valid G) (e : Vec 32) :
    Integrable (fun t => G e (J.paired.param t)) (J.lawAt R h x) := by
  let := J.law_finite R h x
  apply Integrable.of_bound
    (hg.meas.comp ((measurable_const (a:=e)).prodMk
      J.paired.param_cont.measurable)).aestronglyMeasurable 2
  exact Filter.Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hg.bound _ _)

lemma inner_meas (hg : Valid G) : Measurable (J.inner R h x G) := by
  let := J.law_finite R h x
  have hm : Measurable (Function.uncurry (fun e t => G e (J.paired.param t))) :=
    hg.meas.comp (measurable_fst.prodMk (J.paired.param_cont.measurable.comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right (ν:=J.lawAt R h x)).measurable

lemma section_int (hg : Valid G) : Integrable (J.sections R h x G) (cubeLaw 32) := by
  let := J.law_finite R h x
  have hm : Measurable (J.sections R h x G) := by
    have hv : MeasurableSet {e | UnitBox ((J.plane R).solve (normalized I x) e)} := by
      simp only [DR.in_box]
      exact ((J.plane R).cont_solve _).measurable measurableSet_Icc
    exact Measurable.ite hv ((J.inner_meas R h x hg).comp J.extra.param_cont.measurable)
      measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable (2*(J.lawAt R h x).real Set.univ)
  filter_upwards with e
  unfold sections
  split
  · exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _ =>
      (Real.norm_eq_abs _).trans_le (hg.bound _ _))
  rw [norm_zero]
  exact mul_nonneg (by norm_num) measureReal_nonneg

lemma line_expect (hg : Valid G) :
    Expected (cubeLaw 32) (J.lineRead R h x G) (J.read R h x G) :=
  Expected.start ((J.section_int R h x hg).const_mul _)

end Segment
end DN
end FourTerm
