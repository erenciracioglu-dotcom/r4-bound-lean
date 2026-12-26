module

public import FourTermBound.DVRawLip
public import FourTermBound.DVChangedLip

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX

namespace Readout
variable {R : RealSection O} (W : Readout R M)

theorem slow (hK : Disintegrates R.law R.out R.fiber) (hx : 100 ≤ B p)
    (hd : (O.a:ℝ) ≤ B p) (hl : R.LeftBound M) (hf : R.FiberLip)
    (ha : ∀ i j, |W.A i j| ≤ reserveLip p) : W.Slow := by
  intro e he x y r hr hh
  apply le_trans _ (mul_le_mul_of_nonneg_right (reserve_ok hx) hr)
  rw [contrast,contrast,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (W.original_lip hK hx hl hf e he x y r hr hh)
    (W.changed_lip hK hx hd ha e x y r hr hh))

end Readout

/-- DR and DS bounds on the real data, and the small-shift assertion in CX. -/
def BeforeRegular (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  (∀ i ∈ I.sites, |f i| ≤ 1) ∧ Strips S ∧ OutputComparison O ∧
  ∃ (R : RealSection O) (W : Readout R M),
    threshold (B p) S.μ / 5 ≤ forecast M f (R.original M) ∧
    Disintegrates R.law R.out R.fiber ∧ R.LeftBound M ∧ R.FiberLip ∧
    (∀ i j, |W.A i j| ≤ reserveLip p) ∧ W.SmallShifts

lemma BeforeRegular.apply (h : BeforeRegular M f) (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) :
    BeforeTransport M f := by
  obtain ⟨hf,ht,hc,R,W,hg,hK,hl,hr,ha,hs⟩ := h
  have hz := O.dims
  have he : (O.a:ℝ) ≤ B p := (Nat.cast_le.mpr (show O.a ≤ d by omega)).trans hd
  exact ⟨hf,ht,hc,R,W,hg,hK,W.slow hK hx he hl hr ha,hs⟩

end DT
end FourTerm
