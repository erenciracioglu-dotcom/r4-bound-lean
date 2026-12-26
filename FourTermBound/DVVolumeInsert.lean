module

public import FourTermBound.DVRealPortion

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

variable (x : Pt I.n) {G : Insert A}
lemma content_formula (hg : Valid G) :
    Expected volume (J.physical R h x G) (J.vol * J.read R h x G) := by
  have ht := R.R.frame.change_space J.primary J.extra (normalized I x)
    (J.inner_meas R h x hg) (J.section_int R h x hg)
  have he := Expected.mul (R.R.frame.unscaled.jac * J.paired.content) ht
  convert he using 1
  · funext e
    change (J.domain R x).indicator _ e = _ * (J.domain R x).indicator _ e
    by_cases hu : e ∈ J.domain R x
    · simp only [Set.indicator_of_mem hu,Products.insertAt,inner,lawAt,mul_assoc]
    rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu,mul_zero]
  change J.vol * (∫ e, (J.plane R).jac * J.sections R h x G e ∂cubeLaw 32) =
    _ * (J.extra.content * ∫ e, J.sections R h x G e ∂cubeLaw 32)
  rw [integral_const_mul,← R.R.frame.jac_content J.primary J.extra,vol,plane]
  ring

lemma one_read :
    J.read R h x (fun _ _ => 1) = J.volumeAt R h x := by
  have he (e) : J.lineRead R h x (fun _ _ => 1) e =
      J.realMass R h x * ((J.plane R).jac * (J.plane R).inside (normalized I x) e) := by
    unfold lineRead sections Plane.inside
    split
    · rw [mul_one,mul_comm]; rfl
    rw [mul_zero,mul_zero]
  unfold read
  simp_rw [he]
  rw [integral_const_mul,((J.plane R).density_spec _).value,mul_comm]
  rfl

lemma valid_one : Valid (A:=A) (fun _ _ => 1) :=
  ⟨measurable_const,fun _ _ => by norm_num⟩

lemma domain_meas : MeasurableSet (J.domain R x) := R.R.frame.allowed_meas _ _ _

end Segment
end DN
end FourTerm
