module

public import FourTermBound.DVPivots
public import FourTermBound.DVDRChosen
public import FourTermBound.DVDRNumerics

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

abbrev Displayed (R : RealSection O) :=
  DR.Display R.fiber (realPairs p) (exp (-(5*B p)))

def display_version (call : Call p C δ w t I f U) (hg : GroupSize C t m k)
    (W : Displayed R) : DR.Version R.fiber (exp (B p^12)) := by
  have hx := call.forecast.large
  have hh := O.dims
  have ha : (O.a:ℝ) ≤ B p :=
    (Nat.cast_le.mpr (show O.a ≤ d by omega)).trans call.capacity
  exact W.version (exp_pos _) (exp_le_one_iff.mpr (by linarith only [hx]))
    (real_many call O hg) (moment_price hx ha (real_pairs_B hx))

def BeforeChosen (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  (∀ i ∈ I.sites, |f i| ≤ 1) ∧ Strips S ∧ OutputComparison O ∧
  ∃ R : RealSection O,
    threshold (B p) S.μ / 5 ≤ forecast M f (R.original M) ∧
    Disintegrates R.law R.out R.fiber ∧ Nonempty (Displayed R) ∧
    Nonempty (RealOutputs R) ∧ Nonempty (Outer R M)

end DT

def ToChosen (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforeChosen M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToChosen.pivots (h : ToChosen C c δ) : ToPivots C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,hf,ht,hc,R,h,hK,⟨W⟩,hA,hD⟩ := h _ _ _ _ _ _ _ call
  exact ⟨m,k,S,O,M,hg,hf,ht,hc,R,h,hK,⟨DT.display_version call hg W⟩,hA,hD⟩

theorem chosen_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToChosen C c δ) : Claim :=
  pivot_conditional hC hc hc' hδ hδ' forward.pivots

end FourTerm
