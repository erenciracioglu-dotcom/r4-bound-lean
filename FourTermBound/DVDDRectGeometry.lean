module

public import FourTermBound.DVDDRectCost
public import FourTermBound.DVDDFactorization

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

variable {c : Vec d} {a : Pt J.n} {p : Pt d}

variable {h u : Pt J.n} {v : Pt d} {M : ℕ}

variable {R : ℝ}


namespace Rect
variable {l : ℝ}

open Volume
variable {ω : Vec (J.n+d)}

variable (a₀ : Size J d l R)
include a₀

lemma Size.geometry (X : Line J.n d) :
    ∃ U V, V ≤ U ∧ VerticalGenerators U (4000*l^2*R) ∧ Short J X V (13000*l^2*R) ∧
      Nonempty (Sections J X V (56000*l^3*R)) ∧
      Nonempty (Coordinates J X U (J.n+d) (200*R) (600*l*R)) := by
  obtain ⟨W,ω,hw,hh⟩ := packing J d X
  have hp := a₀.pos
  have hl := a₀.unit
  have hc := a₀.initial hh
  have h₁ := a₀.low
  have h₂ := a₀.mid
  have h₃ := a₀.high
  have hn := a₀.dim.trans a₀.le
  obtain ⟨Y,hy,hY⟩ := hw.at_cutoff (K:=200*R) (L:=300*l*R) (by positivity)
    (a₀.fee hc (by positivity) (by linarith only [h₁,hp]))
    (a₀.edge (by linarith only [h₁,h₂,h₃,hp])) (by linarith only [hn,h₁,hp])
  obtain ⟨Z,hz,hZ⟩ := hw.at_cutoff (K:=13000*l^2*R) (L:=14000*l^3*R) (by positivity)
    (a₀.fee hc (by positivity) (by linarith only [h₁,h₂,h₃,hp]))
    (a₀.edge (by linarith only [h₁,h₂,h₃,hp])) (by linarith only [hn,h₁,h₂,h₃,hp])
  refine ⟨plane Y (omitted ω (200*R)),plane Z (omitted ω (13000*l^2*R)),?_,
    hY.generators ?_,hZ.short,hZ.sections ?_,hY.first_frame ?_⟩
  · rw [hz,hy]
    exact nested W ω (by linarith only [h₁,h₂,hp])
  · linarith only [h₁,h₂,a₀.big]
  · linarith only [h₁,h₂,h₃,a₀.big]
  linarith

end Rect
end DD
end FourTerm
