module

public import FourTermBound.DVBandTrace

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

namespace Products
variable (D : Products p a l) (J : Band b l)

variable (h : RealSize p a) (hb : B p ≤ b)

variable {b' : ℝ} (L : Band b' l) (hl : B p ≤ b') {g : Vec l → ℝ}
  (hg : Measurable g) (hc : ∀ x, |g x| ≤ 1) {s : Set (Vec a)} (hs : MeasurableSet s)


open Filter

lemma smooth_int (k : ℕ) : Continuous (D.insertAt J h hb (L.around k)) := by
  have h₁ := (L.around_cont k).measurable.comp J.param_cont.measurable
  have h₂ (x : Vec l) : |L.around k (J.param x)| ≤ 1 := by
    rw [Band.around,abs_of_nonneg (clip_cap _).1]
    exact (clip_cap _).2
  let G := fun y => ∫ t, L.around k (J.param t) ∂D.measureAt J h hb y
  have hu : LipschitzWith ⟨exp (b^12) * ((k:ℝ)*2+16*a),by positivity⟩ G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    apply (D.band_version J h hb).lip h₁ h₂ (L.around_lip J k) (by positivity) dist_nonneg
    intro i
    rw [← Real.norm_eq_abs,← Pi.sub_apply,dist_eq_norm]
    exact norm_le_pi_norm _ _
  exact continuous_const.mul hu.continuous

lemma positive_order (hs : L.region ⊆ J.region) (k : ℕ) (y : Vec a) :
    L.content * D.massAt L h hl y ≤ D.insertAt J h hb (L.around k) y := by
  have hm : Continuous (D.insertAt L h hl (fun _ => 1)) :=
    continuous_const.mul (D.mass_cont L h hl)
  apply Band.test_order hm (D.smooth_int J h hb L k) _ y
  intro s hme
  have hu : ∀ x, |L.around k x| ≤ 1 := by
    intro x
    rw [Band.around,abs_of_nonneg (clip_cap _).1]
    exact (clip_cap _).2
  obtain ⟨ha,A⟩ := D.box_trace L h hl (g:=fun _ => 1) measurable_const (by simp) hme
  obtain ⟨hc,C⟩ := D.box_trace J h hb (L.around_cont k).measurable hu hme
  refine ⟨A.finite,C.finite,?_⟩
  rw [A.value,C.value]
  apply integral_mono ha hc
  intro x
  unfold track
  by_cases hx : x ∈ L.region
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (hs hx),L.around_one k hx]
  rw [Set.indicator_of_notMem hx]
  exact Set.indicator_nonneg (fun z _ =>
    Set.indicator_nonneg (fun _ _ => (clip_cap _).1) _) _

end Products
end DN
end FourTerm
