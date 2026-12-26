module

public import FourTermBound.DVXSmallBills

@[expose] public section

/-!
# Astra's size conditions for the block of the kept variables of a window

Written by Claude (step C7 for `SampleContacts`, layer A of the final step).
`window_contacts` asks, for every partner dimension `f'` up to a bound, for
Astra's structure `DH.Pairs.Room` on the box of the kept variables of the
window. `head_room` gives it for the variables kept by the length of their
side (`longAxis A τ`), from conditions between numbers: the dimensions of the
test are at most `B p` by the data of the window, the costs are monotone in
them, and the edges of the block are long by `kept_edge_lt`.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

open DN DN.LiftLaw DP DT Cubes Cubes.Count DH

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {A : Chart p w U}

/-- Astra's size conditions on the box of the kept variables of a window. -/
theorem head_room (Z : Window A) {τ Lw Bc Cc Fm : ℝ} (f' : ℕ) (hf : (f':ℝ) ≤ Fm)
    (hLB : B p ≤ Lw) (hFL : Fm ≤ Lw) (hBcL : Lw ≤ Bc)
    (hBcS : (7*(B p + Fm)+4)*(Lw+Lw) ≤ Bc) (hBcR : (12*B p+9)*Lw ≤ Bc)
    (hBcE : 8*Bc + 1 ≤ τ - B p) (hCc9 : 9*Bc ≤ Cc) (hCck : B p*(9*Bc) ≤ Cc) :
    DH.Pairs.Room (Groups.head (restrict Z.V (frontEquiv (longAxis A τ)))).box
      Z.item.d Z.item.k f' Lw Bc Cc := by
  have hb : 100 ≤ B p := A.big
  have hd : (Z.item.d:ℝ) ≤ B p := Z.data.horiz
  have hk : (Z.item.k:ℝ) ≤ B p := Z.data.central
  have hd0 : (0:ℝ) ≤ Z.item.d := Nat.cast_nonneg _
  have hf0 : (0:ℝ) ≤ f' := Nat.cast_nonneg _
  have hL1 : 1 ≤ Lw := by linarith only [hb,hLB]
  have hBc0 : 0 ≤ Bc := by linarith only [hL1,hBcL]
  have hx0 : 0 ≤ 7*(B p + Fm)+4 := by linarith only [hb,hf0,hf]
  have hsize : (Z.item.d:ℝ) + f' ≤ Bc := by
    have h := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ Lw+Lw by linarith only [hL1]) hx0
    linarith only [h,hBcS,hd,hf,hb,hf0]
  refine ⟨hL1,hBcL,hd.trans hLB,hk.trans hLB,hf.trans hFL,?_,?_,?_,?_,hCc9,?_⟩
  · push_cast
    exact hsize
  · show (7*((Z.item.d + f' : ℕ):ℝ)+4)*(Lw+Lw) ≤ Bc
    push_cast
    exact (mul_le_mul_of_nonneg_right (by linarith only [hd,hf])
      (by linarith only [hL1])).trans hBcS
  · show (12*(Z.item.d:ℝ)+9)*Lw ≤ Bc
    exact (mul_le_mul_of_nonneg_right (by linarith only [hd])
      (by linarith only [hL1])).trans hBcR
  · exact fun i => kept_edge_lt Z (by linarith only [hBc0]) hBcE i
  · exact (mul_le_mul_of_nonneg_right hk (by linarith only [hBc0])).trans hCck

end DX
end FourTerm
