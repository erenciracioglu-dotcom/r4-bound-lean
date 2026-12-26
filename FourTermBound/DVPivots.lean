module

public import FourTermBound.DVBeforeOuter
public import FourTermBound.DVDRVersion
public import FourTermBound.DVDRPrice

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

variable {R : RealSection O}

theorem version_lip (hx : 100 ≤ B p) (ha : (O.a:ℝ) ≤ B p)
    (W : DR.Version R.fiber (exp (B p^12))) : R.FiberLip := by
  intro g hg hb hl x y r hr he
  have hv : 0 ≤ reserveLip p := (exp_pos _).le
  exact (W.lip hg hb hl (by positivity) hr he).trans
    (mul_le_mul_of_nonneg_right (pivot_price hx ha) hr)

def BeforePivots (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  (∀ i ∈ I.sites, |f i| ≤ 1) ∧ Strips S ∧ OutputComparison O ∧
  ∃ R : RealSection O,
    threshold (B p) S.μ / 5 ≤ forecast M f (R.original M) ∧
    Disintegrates R.law R.out R.fiber ∧ Nonempty (DR.Version R.fiber (exp (B p^12))) ∧
    Nonempty (RealOutputs R) ∧ Nonempty (Outer R M)

end DT

def ToPivots (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforePivots M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToPivots.outer (h : ToPivots C c δ) : ToOuter C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,hf,ht,hc,R,h,hK,⟨W⟩,hA,hD⟩ := h _ _ _ _ _ _ _ call
  have hd := O.dims
  have ha : (O.a:ℝ) ≤ B p :=
    (Nat.cast_le.mpr (show O.a ≤ d by omega)).trans call.capacity
  exact ⟨m,k,S,O,M,hg,hf,ht,hc,R,h,hK,DT.version_lip call.forecast.large ha W,hA,hD⟩

theorem pivot_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToPivots C c δ) : Claim :=
  outer_conditional hC hc hc' hδ hδ' forward.outer

end FourTerm
