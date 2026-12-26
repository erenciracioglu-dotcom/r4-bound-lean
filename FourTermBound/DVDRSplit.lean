module

public import FourTermBound.DVDROn
public import FourTermBound.DVDRFamily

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

theorem Display.disintegrates (W : Display K l κ) (hk : 0 < κ) (hl : 2 ≤ l)
    (hp : Measurable P) (hK : ∀ p, IsFiniteMeasure (K p))
    (hf : Family W.V) (hc : Correct W.V P) (hr : Refresh W.V) :
    Disintegrates (cubeLaw m) P K where
  measurable := hp
  on_output p := by
    let _ := hK p
    exact W.on hk hl hp hc p
  split g hg hb := by
    have hm : Measurable (Function.uncurry fun x => (W.V x).read g) := hf.read hg
    have he := mix (μ:=cubeLaw m) (ν:=volume) hm
      (((W.chosen.selection hk).good hk hl).mono fun x hx => (W.V x).average hx hg hb)
    have ht : (fun p => ∫ x, (W.V x).read g p ∂cubeLaw m) = fun p => ∫ z, g z ∂K p :=
      funext fun p => (W.solve g hg hb p).value
    rw [ht,hr g hg hb] at he
    exact he.toExpected

end DR
end FourTerm
