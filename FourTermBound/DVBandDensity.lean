module

public import FourTermBound.DVBandPairs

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

def measureAt (h : RealSize p a) (hb : B p ≤ b) :=
  (D.onBand J h.large hb).law h.two

def massAt (h : RealSize p a) (hb : B p ≤ b) (v : Vec a) :=
  ∫ _x, (1:ℝ) ∂D.measureAt J h hb v

lemma bound_unit (hp : 100 ≤ B p) (hb : B p ≤ b) : exp (-(5*b)) ≤ 1 :=
  exp_le_one_iff.mpr (by linarith only [hp,hb])

theorem is_finite (v : Vec a) : IsFiniteMeasure (D.measureAt J h hb v) :=
  (D.onBand J h.large hb).finite h.two (exp_pos _) (bound_unit h.large hb) h.many v

theorem band_split :
    Disintegrates (cubeLaw l) (fun x => D.out (J.param x)) (D.measureAt J h hb) := by
  rw [show (fun x => D.out (J.param x)) = _ from
    (funext (D.mapped J h.large hb)).symm]
  exact (D.onBand J h.large hb).split h.two (exp_pos _) (bound_unit h.large hb) h.many

def band_version (h : RealSize p a) (hb : B p ≤ b) :
    DR.Version (D.measureAt J h hb) (exp (b^12)) :=
  ((D.onBand J h.large hb).explicit h.two (exp_pos _) (bound_unit h.large hb)
    h.many).toDisplay.version (exp_pos _) (bound_unit h.large hb) h.many
      (moment_price (h.large.trans hb) (h.small.trans hb) ((real_pairs_B h.large).trans hb))

lemma massAt_cap (v : Vec a) : |D.massAt J h hb v| ≤ exp (b^12) := by
  have hx : 0 ≤ D.massAt J h hb v := integral_nonneg (fun _ => zero_le_one)
  rw [abs_of_nonneg hx]
  exact (D.band_version J h hb).mass v

lemma massAt_lip {v w : Vec a} {r : ℝ} (hr : 0 ≤ r) (hv : ∀ i, |v i-w i| ≤ r) :
    |D.massAt J h hb v - D.massAt J h hb w| ≤ exp (b^13)*r := by
  have hg : UnitLip (fun _ : Vec l => (1:ℝ)) 0 := by
    intro x y _ _ d _ _
    simp
  apply ((D.band_version J h hb).lip measurable_const (by simp) hg le_rfl hr hv).trans
  apply mul_le_mul_of_nonneg_right _ hr
  rw [zero_add]
  have hl := h.large.trans hb
  have he : 16*(a:ℝ) ≤ exp (16*b) := by
    linarith only [add_one_le_exp (16*b),h.small.trans hb]
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hl (by decide : 12 < 13),
    le_self_pow₀ (by linarith only [hl] : 1 ≤ b) (by decide : (12:ℕ) ≠ 0),hl]

end Products
end DN
end FourTerm
