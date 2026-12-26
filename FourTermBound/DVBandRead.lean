module

public import FourTermBound.DVBandSupport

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


lemma mass_rule {g : Vec a → ℝ} (hg : Measurable g) (hc : ∀ z, |g z| ≤ 1) :
    Expected volume (fun y => D.massAt J h hb y * g y)
      (∫ t, g (D.out (J.param t)) ∂cubeLaw l) := by
  have hs := D.band_split J h hb
  have hr := hs.split (fun t => g (D.out (J.param t))) (hg.comp hs.measurable) (fun _ => hc _)
  have he (y) : (∫ t, g (D.out (J.param t)) ∂D.measureAt J h hb y) =
      D.massAt J h hb y * g y := by
    apply Eq.trans (b:=∫ _t, g y ∂D.measureAt J h hb y)
    · apply integral_congr_ae
      exact (hs.on_output y).mono fun t ht => congrArg g ht
    rw [massAt,integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one]
  simp_rw [he] at hr
  exact hr

end Products
end DN
end FourTerm
