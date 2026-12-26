module

public import FourTermBound.DVOutputSubmass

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


lemma same_domain (hs : J.region = L.region) (hc : J.content = L.content)
    (y : Vec a) : D.massAt J h hb y = D.massAt L h hl y := by
  let c : Vec l → ℝ := fun _ => 1
  let X := D.insertAt J h hb c
  let Y := D.insertAt L h hl c
  have hx : Continuous X := continuous_const.mul (D.mass_cont J h hb)
  have hy : Continuous Y := continuous_const.mul (D.mass_cont L h hl)
  have he (s : Set (Vec a)) (hm : MeasurableSet s) :
      Integrable (s.indicator X) ∧ Integrable (s.indicator Y) ∧
      (∫ z, s.indicator X z) = ∫ z, s.indicator Y z := by
    have h₁ := (D.box_trace J h hb (g:=c) measurable_const (by simp [c]) hm).2
    have h₂ := (D.box_trace L h hl (g:=c) measurable_const (by simp [c]) hm).2
    refine ⟨h₁.finite,h₂.finite,h₁.value.trans (Eq.trans ?_ h₂.value.symm)⟩
    rw [track,track,hs]
  have he' : X y = Y y := le_antisymm
    (Band.test_order hx hy (fun s hm =>
      ⟨(he s hm).1,(he s hm).2.1,(he s hm).2.2.le⟩) y)
    (Band.test_order hy hx (fun s hm =>
      ⟨(he s hm).2.1,(he s hm).1,(he s hm).2.2.ge⟩) y)
  change J.content * D.massAt J h hb y = L.content * D.massAt L h hl y at he'
  rw [← hc] at he'
  exact mul_left_cancel₀ J.content_pos.ne' he'

end Products
end DN
end FourTerm
