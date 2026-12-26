module

public import FourTermBound.DVDDCharge
public import FourTermBound.DVDDGenerators
public import FourTermBound.DVDDSections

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

open Volume

/-- A product bound without a cutoff, phase or correlation assumption. -/
def Packing : Prop :=
  ∀ (J : Box) (d : ℕ) (X : Line J.n d), ∃ W ω, Family J X W ω ∧
    (∏ i, ω i)*(J.sites.card:ℝ) ≤ 4^(J.n+d)

attribute [local irreducible] npowRec in
theorem Packing.geometry (h : Packing) (D : ℕ) : Geometry D := by
  intro J N b hb _ hs hl d X hd
  obtain ⟨W,ω,hw,hh⟩ := h J d X
  have hp : 1 ≤ b := by linarith only [hb]
  have hn := dimension hb hs hd
  have hc := initial hb hn hh
  obtain ⟨Y,hy,hY⟩ := hw.at_cutoff (K:=b^300) (L:=b^600) (by positivity)
    (price hb hn hc (by decide) (by decide))
    (long_edge hb hs hl (pow_le_pow_right₀ hp (by decide)) (pow_le_pow_right₀ hp (by decide)))
    (hn.trans (pow_le_pow_right₀ hp (by decide)))
  obtain ⟨Z,hz,hZ⟩ := hw.at_cutoff (K:=b^910) (L:=b^1220) (by positivity)
    (price hb hn hc (by decide) (by decide))
    (long_edge hb hs hl (pow_le_pow_right₀ hp (by decide)) le_rfl)
    (hn.trans (pow_le_pow_right₀ hp (by decide)))
  refine ⟨plane Y (omitted ω (b^300)),plane Z (omitted ω (b^910)),J.n+d,
    ?_,hY.generators ?_,hZ.short,hZ.sections ?_,hn,hY.first_frame ?_⟩
  · rw [hz,hy]
    exact nested W ω (pow_le_pow_right₀ hp (by decide))
  · linarith only [one_le_pow₀ hp (n:=600),DG.power_room hb (by decide : 600 < 900)]
  · linarith only [one_le_pow₀ hp (n:=1220),DG.power_room hb (by decide : 1220 < 1240)]
  linarith only [one_le_pow₀ hp (n:=600),DG.power_room hb (by decide : 600 < 610)]

end DD
end FourTerm
