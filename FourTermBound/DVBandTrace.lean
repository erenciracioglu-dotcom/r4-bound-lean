module

public import FourTermBound.DVTestOrder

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

def insertAt (g : Vec l → ℝ) (y : Vec a) :=
  J.content * ∫ t, g (J.param t) ∂D.measureAt J h hb y

def track (g : Vec l → ℝ) (s : Set (Vec a)) :=
  J.region.indicator (fun x => s.indicator (fun _ => g x) (D.out x))

include hg hc hs in
lemma box_trace :
    Integrable (D.track J g s) ∧
    Expected volume (s.indicator (D.insertAt J h hb g)) (∫ x, D.track J g s x) := by
  let F := fun x => s.indicator (fun _ => g x) (D.out x)
  have h₀ : Measurable D.out := by unfold out; fun_prop
  have hf : Measurable F := by
    have he : F = (D.out ⁻¹' s).indicator g := rfl
    exact he ▸ hg.indicator (h₀ hs)
  have ht (t : Vec l) : |F t| ≤ 1 := by
    by_cases hx : D.out t ∈ s
    · simpa only [F,Set.indicator_of_mem hx] using hc t
    simp [F,hx]
  have hi : Integrable (fun t => F (J.param t)) (cubeLaw l) :=
    Integrable.of_bound (hf.comp J.param_cont.measurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le (ht _))
  have hv := J.change_variables hf hi
  refine ⟨hv.finite,?_⟩
  have hu := D.band_split J h hb
  have hw := Expected.mul J.content (hu.split (fun t => F (J.param t))
    (hf.comp J.param_cont.measurable) (fun _ => ht _))
  have he (y) : J.content * (∫ t, F (J.param t) ∂D.measureAt J h hb y) =
      s.indicator (D.insertAt J h hb g) y := by
    have h₁ := integral_congr_ae ((hu.on_output y).mono fun t ho =>
      show F (J.param t) = s.indicator (fun _ => g (J.param t)) y from
        congrArg (s.indicator (fun _ => g (J.param t))) ho)
    rw [h₁]
    by_cases hy : y ∈ s
    · simp only [Set.indicator_of_mem hy]; rfl
    simp [hy]
  unfold track
  rw [hv.value]
  simp_rw [he] at hw
  exact hw

end Products
end DN
end FourTerm
