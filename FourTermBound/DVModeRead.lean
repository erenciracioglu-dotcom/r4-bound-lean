module

public import FourTermBound.DVModeOuter
public import FourTermBound.DVRowHeights

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

open CX
variable {t : ℕ} {L B : ℝ} {H₀ : AddSubgroup (Vec k)}

open Smoothing
variable {W : Signal.Coordinates F H₀ J.sites b B r t}
  {g : Orbit n d k} {P : DI.Sample.Path n J.n} {K₀ : Vec t →ₗ[ℝ] Signal.Pair d k}
  {z : Vec t}
variable {θ : Pt J.n → Vec t} {u : Pt t} {a : Pt J.n → ℝ}
open Signal.Selection

theorem Shape.reading (h : Shape W g P K₀) (hH : 8*B ≤ H)
    (ha : ∀ y, |a y| ≤ 1) (hu : u ∈ rowsAt W.test a θ) :
    ∃ (Q : Exterior (whole J) H d k) (v : Vec k) (c : ℂ), Bounded v 1 ∧ ‖c‖ = 1 ∧
      Signal.tiny (12*B) t/2 < avg (whole J).support (fun y =>
        Signal.oriented c a θ u y * Q.atPoint F v y (pointAt g (site P y))) := by
  obtain ⟨z,c,hz,hc,hs⟩ := Signal.select_angle hu
  obtain ⟨Q,hQ⟩ := h.constant_outer hH hz
  let R (y) := Q.evaluate F y (pointAt g (site P y))
  have he : Signal.tiny (12*B) t/2 < avg J.sites (fun y =>
      Signal.oriented c a θ u y * (Signal.projected F H₀).F (R y).1 (R y).2) := by
    refine hs.trans_eq (avg.congr ?_)
    intro y hy
    rw [W.test.apply hy,hQ y hy]
    rfl
  obtain ⟨v,hv,hr⟩ := Signal.pick F H₀ (fun y => (R y).1) (fun y => (R y).2)
    ⟨_,J.origin⟩ (fun y _ => Signal.oriented_bound hc ha _ _ y) he
  refine ⟨Q,v,c,hv,hc,?_⟩
  rw [whole_support]
  simp only [Exterior.shifted]
  exact hr

end DH
end FourTerm
