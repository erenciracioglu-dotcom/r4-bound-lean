module

public import FourTermBound.DVDEWindow
public import FourTermBound.DVDEParentScope
public import FourTermBound.DVDEWitness

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}

open DH Control DJ
variable {F : Test d k} {g : Orbit I.n d k} {j : Pt k} {T : Vec d → ℂ}
  {S : DK.Frame k} {U : Forms I.n}

variable (h : Setting I b)
include h

lemma Setting.tracked (hf : Data F b) (ht : DJ.Mode F b j T) (hc : Child I D o q V)
    (hd : 0 < D) (hq : 0 < q) (hr : (q:ℝ) ≤ exp (b^6))
    (he : ((D*q:ℕ):ℝ) ≤ exp (b^34))
    (hm : exp (-(2*b^6)) ≤ ‖cavg V.support (modeValue g j T)‖) :
    Tracked (cell I D o) F g j (scale b) := by
  have hb := h.base
  have hs := scale_low hb
  have h₀ := basic hb (by decide : 0 < 6)
  have h₁ : (V.step:ℝ) ≤ exp (b^34) := by rwa [hc.step]
  have hl : V.box.Long (30000*(2*b)^3*(10*b^6)) := by
    intro i
    apply le_trans _ (h.side hc.lower h₁ i)
    linarith only [room hb (by decide : 9 < 21),basic hb (by decide : 0 < 9),hb]
  obtain ⟨C⟩ := record hf (large hb) h.dim ht hl hm
  let E := previous hc.step hd hq hr (by linarith only [hb,h₀]) C
  apply track (P:=earlier V D hd) _ _ (hc.wide hd (scope_cost hb hr)) E
  · exact ⟨scale_base hb,h.dim.trans (by linarith only [hs,h₀,hb]),
      hf.horiz.trans (by linarith only [hs,h₀,hb]),h.eight hc.lower h₁⟩
  exact DD.low_raise (proj_low hf (large hb) ht) hs

lemma Setting.mode (hf : Data F b) (ht : DJ.Mode F b j T) (hv : Child I D o q V)
    (hw : Child I D o q W) (hd : 0 < D) (hq : 0 < q) (hr : (q:ℝ) ≤ exp (b^6))
    (he : ((D*q:ℕ):ℝ) ≤ exp (b^34))
    (hm : 2*exp (-(2*b^6)) ≤ gap V W (modeValue g j T)) :
    Tracked (cell I D o) F g j (scale b) := by
  rcases gap.large hm with hh|hh
  · exact h.tracked hf ht hv hd hq hr he hh
  exact h.tracked hf ht hw hd hq hr he hh

end Branch

end DE
end FourTerm
