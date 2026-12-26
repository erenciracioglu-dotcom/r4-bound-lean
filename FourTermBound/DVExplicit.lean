module

public import FourTermBound.DVChosen
public import FourTermBound.DVDRSupportCheck
public import FourTermBound.DVDRRefresh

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

abbrev Expl (R : RealSection O) :=
  DR.Explicit R.fiber R.out (realPairs p) (exp (-(5*B p)))

lemma split_explicit (A : RealOutputs R) (W : Expl R) (hl : 6 ≤ realPairs p) :
    Disintegrates R.law R.out R.fiber := by
  rw [A.uniform]
  exact W.split (exp_pos _) (by omega) (by rw [A.out]; exact meas_values _) R.finite

def BeforeExplicit (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  (∀ i ∈ I.sites, |f i| ≤ 1) ∧ Strips S ∧ OutputComparison O ∧
  ∃ R : RealSection O,
    threshold (B p) S.μ / 5 ≤ forecast M f (R.original M) ∧
    Nonempty (Expl R) ∧ Nonempty (RealOutputs R) ∧ Nonempty (Outer R M)

end DT

def ToExplicit (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforeExplicit M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToExplicit.chosen (h : ToExplicit C c δ) : ToChosen C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,hf,ht,hc,R,h,⟨W⟩,⟨A⟩,hD⟩ := h _ _ _ _ _ _ _ call
  exact ⟨m,k,S,O,M,hg,hf,ht,hc,R,h,DT.split_explicit A W call.forecast.realLo,⟨W.toDisplay⟩,⟨A⟩,hD⟩

theorem explicit_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToExplicit C c δ) : Claim :=
  chosen_conditional hC hc hc' hδ hδ' forward.chosen

end FourTerm
