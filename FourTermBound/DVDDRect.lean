module

public import FourTermBound.DVDDRectGeometry
public import FourTermBound.DVDDRectEntries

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

/-- DD for unequal sides, with separate dimension and correlation parameters. -/
theorem Size.factor (hg : LowLaw G R) (hz : Quadratic Z) (hφ : Amplitude φ R)
    (hh : exp (-R) ≤ ‖observed J φ G X c Z‖) :
    Nonempty (Output J G X Z (200000*l^3*R)) := by
  obtain ⟨P,hp⟩ := has_polar G X hz
  have h₁ := a₀.low
  have h₂ := a₀.mid
  have h₃ := a₀.high
  have hm := a₀.big
  have h₀ := a₀.pos
  have hl := a₀.unit
  have hn := a₀.dim.trans a₀.le
  have hd := hn
  rw [Nat.cast_add] at hd
  have ht := entries hp hz hφ hm (by linarith only [hd,Nat.cast_nonneg (α:=ℝ) J.n])
    (by linarith only [hd,Nat.cast_nonneg (α:=ℝ) d]) hh
  obtain ⟨U,V,hle,hU,hV,⟨S⟩,⟨E⟩⟩ := a₀.geometry X
  have hx : ((J.n+d:ℕ):ℝ) ≤ 600*l*R := by linarith only [hn,h₁,hm]
  have hc : ((J.n+d:ℕ):ℝ)*(((J.n+d:ℕ):ℝ)*(101*R)) + (600*l*R+600*l*R) ≤
      4000*l^2*R := by
    have hw := mul_le_mul a₀.dim (mul_le_mul_of_nonneg_right a₀.dim
      (show 0 ≤ 101*R by positivity)) (by positivity) hl.le
    linarith only [hw,h₂,h₁,hm]
  have ha : 101*R+4*(600*l*R) ≤ 4000*l^2*R := by linarith only [h₂,h₁,hm]
  obtain ⟨F,q,hq⟩ := E.assemble ht hp.symm hx hc ha
  have hr := hq.restrict hp (low_raise hg (by linarith only [h₂,h₁,hm])) hU hV hle
    (by linarith only [h₂,h₁,hm])
  exact S.factor hr hq.symm hq.integer hq.pos hq.cost hz
    (by linarith only [h₁,h₂,h₃,hm]) (by linarith only [h₁,h₂,h₃,hm])
    (hq.slow hp S hle (by positivity) (by linarith only [h₁,h₂,h₃,hm]))

end Rect
end DD
end FourTerm
