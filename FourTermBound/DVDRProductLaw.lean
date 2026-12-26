module

public import FourTermBound.DVDRCertified
public import FourTermBound.DVDRCanonical

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

variable {l : ℕ} {κ : ℝ}

namespace Pairs
variable (D : Pairs a l m κ)

variable (hl : 2 ≤ l)

def law (hl : 2 ≤ l) := fiberLaw (D.view hl)

variable (hk : 0 < κ) (hu : κ ≤ 1) (ha : a+3 ≤ l)

def explicit (hk : 0 < κ) (hu : κ ≤ 1) (ha : a+3 ≤ l) :
    Explicit (D.law hl) D.out l κ where
  toDisplay := displayLaw (D.family hl) (D.selection hl) hk hu ha
  regular := D.family hl
  out := D.correct hl
  slots := D.resampling hl

include hk hu ha in
theorem finite (p : Vec a) : IsFiniteMeasure (D.law hl p) :=
  law_finite (D.family hl) ((D.family hl).integrable (D.selection hl) hk hu ha) p

include hk hu ha in
theorem mass (p : Vec a) :
    (D.law hl p).real Set.univ ≤ (2/κ)^(a+1)+(2/κ*2)^(a+1)*(a*l)*2 := by
  have h := ((D.explicit hl hk hu ha).toDisplay.version hk hu ha le_rfl).mass p
  simpa only [integral_const,smul_eq_mul,mul_one] using h

include hk hu ha in
theorem split : Disintegrates (cubeLaw m) D.out (D.law hl) :=
  (D.explicit hl hk hu ha).split hk hl D.out_cont.measurable (D.finite hl hk hu ha)

end Pairs
end DR
end FourTerm
