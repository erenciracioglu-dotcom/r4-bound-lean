module

public import FourTermBound.DVDSSelect

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory DT CX
attribute [local irreducible] K E B P T rank
namespace DS

variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

/-- The three-factor forecast (DS (2)-(3)), with the DN-DQ data
needed to read it. The integral over the extra spatial variables has
not yet been specialized. -/
def Returned (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  U.W.mem S.b ∧ Nonempty (DL.Axes O) ∧
  ∃ R : Return O, Plane.Controlled p R.V ∧ R.BoundedLeft ∧
    ∀ h : RealSize p O.a, exp (-(B p^5))/4 ≤ R.score M h f

end DS

def ToReturn (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DS.Returned M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToReturn.axes (h : ToReturn C c δ) : ToAxes C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,ht,ha,R,hV,hb,hs⟩ := h _ _ _ _ _ _ _ call
  have hh := DT.enough_pairs call O hg
  exact ⟨m,k,S,O,M,hg,R.before M ht ha hV hb hh (hs hh)⟩

theorem return_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToReturn C c δ) : Claim :=
  axes_conditional hC hc hc' hδ hδ' forward.axes

end FourTerm
