module

public import FourTermBound.DVDRIndividual
public import FourTermBound.DVDRChosen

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

variable {l : ℕ} {κ : ℝ} {V : Vec m → View a m}

variable {P : Vec m → Vec a} {K : Vec a → Measure (Vec m)}

def Correct (V : Vec m → View a m) (P : Vec m → Vec a) :=
  ∀ x, UnitBox x → ∀ s t, P ((V x).join s t) = (V x).A.apply s t

def Refresh (V : Vec m → View a m) :=
  ∀ g : Vec m → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
    (∫ x, ∫ t, ∫ s, g ((V x).join s t) ∂cubeLaw a ∂cubeLaw a ∂cubeLaw m) =
      ∫ z, g z ∂cubeLaw m

lemma Display.on (W : Display K l κ) (hk : 0 < κ) (hl : 2 ≤ l)
    (hp : Measurable P) (hc : Correct W.V P) (p : Vec a) [IsFiniteMeasure (K p)] :
    ∀ᵐ z ∂K p, P z = p := by
  let U := {z | ¬P z = p}
  have hu : MeasurableSet U := (measurableSet_eq_fun hp measurable_const).compl
  let f := U.indicator (1:Vec m → ℝ)
  have hf : Measurable f := measurable_const.indicator hu
  have hb (z : Vec m) : |f z| ≤ 1 := by
    by_cases hz : z ∈ U <;> simp [f,hz]
  rw [ae_iff,← measureReal_eq_zero_iff,← integral_indicator_one hu,← (W.solve f hf hb p).value]
  apply integral_eq_zero_of_ae
  filter_upwards [(W.chosen.selection hk).good hk hl,ae_box] with x hx hu'
  have ht (t : Vec a) : (W.V x).value f p t = 0 := by
    have he : (W.V x).join ((W.V x).A.solve p t) t ∉ U := by
      change ¬ ¬ P _ = p
      rw [hc x hu',(W.V x).A.reconstruct hx]
      simp
    unfold View.value
    split
    · exact Set.indicator_of_notMem he _
    rfl
  simp only [View.read,ht,integral_zero,mul_zero,Pi.zero_apply]

end DR
end FourTerm
