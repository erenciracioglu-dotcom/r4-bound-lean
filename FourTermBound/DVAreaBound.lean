module

public import FourTermBound.DVWideWindow
public import FourTermBound.DVIntegralMajorant
public import FourTermBound.DVPackingPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL.Packing
open MeasureTheory Grid Local DT Smoothing
attribute [local irreducible] K E B P T rank
variable {p C d : ℕ} {w t δ : ℝ} {I : Box} {f : Pt I.n → ℝ} {U : Fiber I d}
  (call : Call p C δ w t I f U)

open FiberSum FiberSum.Cover
open scoped ENNReal
variable {γ χ : Type} [Fintype γ] [DecidableEq γ] [Fintype χ] {M : Matrix γ γ ℝ}
  {S : RealAxes U.W γ} {v R : ℝ} {D : Code S M χ} {σ : χ → ℝ} {c : Vec d}

include call

omit [DecidableEq γ] in
lemma shifted_bound (hd : Bounds D σ v R) (hc : U.W.mem c) (i : Pt I.n) (u : γ → ℝ) :
    ENNReal.ofReal (shifted c v (value U.C i) (S.embed (M.mulVec u))) ≤
      coverCost D σ R (value U.C i - c) u := by
  have hw := window call
  unfold shifted
  by_cases hz : wide (DM.read v c (value U.C i + S.embed (M.mulVec u))) = 0
  · rw [hz,ENNReal.ofReal_zero]
    exact bot_le
  apply le_trans (b:=(1:ℝ≥0∞)) (by
    simpa using ENNReal.ofReal_le_ofReal (hw.cap (DM.read v c (value U.C i + S.embed (M.mulVec u)))).2)
  apply covers_one hd (kernel_sub (call.quality.inside i) hc) u
    (integers (value U.C i + S.embed (M.mulVec u) - c))
  intro k
  have hk := hw.stop _ hz k
  rw [DM.read,arg,abs_div,abs_of_pos hd.pos,div_le_iff₀ hd.pos] at hk
  rw [sub_add_eq_add_sub]
  exact hk

theorem translated_bound (hd : Bounds D σ (chartWidth (B p) w) R)
    (hm : M.det ≠ 0) (hc : U.W.mem c) :
    occupancy U c (chartWidth (B p) w) ≤
      volumeFactor M σ * (11*R)^(Fintype.card γ+Fintype.card χ) + siteLoss p := by
  have hR := zero_le_one.trans hd.large
  rw [← sub_le_iff_le_add]
  apply le_trans _ (price_le hd.scales hd.large)
  apply from_integrals (s:=I.sites)
    (f:=fun i u => shifted c (chartWidth (B p) w) (value U.C i) (S.embed (M.mulVec u)))
    (g:=fun i => coverCost D σ R (value U.C i - c)) I.present (by unfold price; positivity)
  · exact fun _ _ _ => ((window call).cap _).1
  · exact fun i _ => shifted_bound call hd hc i
  · exact fun i _ => cost_meas D _
  · exact fun i _ => (cost_value D hm hR _).le
  exact fun u => occupy_le call c (S.inside _)

end DL.Packing
end FourTerm
