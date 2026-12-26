module

public import FourTermBound.DVCXSmooth

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {ν : Measure (Vec m)} [IsProbabilityMeasure ν] {P : Vec m → Vec a}
    {K : Vec a → Measure (Vec m)} {Q : Vec m → Vec b} {F : Trial a b} {s ε : ℝ}

/-- Only the small translations of CX (2) on the support of the tent
are used. The auxiliary measurements Q here already include the adjustment. -/
def ShiftControl (ν : Measure (Vec m)) (P : Vec m → Vec a) (Q : Vec m → Vec b) (s ε : ℝ) :=
  ∀ v : Vec a, (∀ i, |v i| ≤ s) → ∀ F : Trial a b, Allowed F →
    (∫ z, F (P z,Q z) ∂ν) - evaluate ν P Q F v ≤ ε

theorem ShiftControl.average (h : ShiftControl ν P Q s ε) (hs : 0 < s)
    (hP : Measurable P) (hQ : Measurable Q) (hF : Allowed F) :
    (∫ z, F (P z,Q z) ∂ν) - (∫ v, tentKernel s v * evaluate ν P Q F v) ≤ ε := by
  let x := (∫ z, F (P z,Q z) ∂ν) - ε
  have hd : Density (tentKernel (a:=a) s) := tent_density hs
  have hp (v : Vec a) : tentKernel s v * x ≤ tentKernel s v * evaluate ν P Q F v := by
    by_cases ht : tentKernel s v = 0
    · rw [ht,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (hd.nonneg v)
    exact sub_le_comm.mp (h v (kernel_support hs ht) F hF)
  have hl := integral_mono (hd.finite.mul_const x) (shifted_integrable hs hP hQ hF) hp
  rw [integral_mul_const,hd.unit,one_mul] at hl
  exact sub_le_comm.mp hl

theorem ShiftControl.joint (h : ShiftControl ν P Q s ε) (hs : 0 < s)
    (hK : Disintegrates ν P K) (hQ : Measurable Q) :
    (diff ν P K Q s).JointBound ε := by
  intro F hF
  have h₁ := raw_expected hK hQ hF
  have h₂ := smooth_expected (ν:=ν) hs hK.measurable hQ hF
  refine ⟨h₁.finite.sub h₂.finite,?_⟩
  change (∫ y, rawTrial K Q F y - smoothTrial ν P Q s F y) ≤ ε
  rw [integral_sub h₁.finite h₂.finite,h₁.value,h₂.value]
  exact h.average hs hK.measurable hQ hF

end CX
end FourTerm
