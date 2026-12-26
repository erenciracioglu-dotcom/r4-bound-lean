module

public import FourTermBound.DVDNAvailable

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

/-- The DS conclusion with explicit integer spatial draws and the
original long progressions. This is the corrected DN law. -/
def Repaired (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  U.W.mem S.b ∧ Nonempty (DL.Axes O) ∧
  ∃ (R : Return O) (F : DN.Frame p I)
      (J : DN.LongSlice p S.V.step I.n) (L : DN.LongSlice p S.V.step 32),
    R.V = F.plane J L ∧ R.BoundedLeft ∧
    ∀ h : RealSize p O.a, exp (-(B p^5))/4 ≤ R.score M h f

end DS

def ToRepaired (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DS.Repaired M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToRepaired.toReturn (h : ToRepaired C c δ) : ToReturn C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,ht,ha,R,F,J,L,he,hb,hs⟩ := h _ _ _ _ _ _ _ call
  refine ⟨m,k,S,O,M,hg,ht,ha,R,?_,hb,hs⟩
  rw [he]
  exact F.controlled J L call.forecast.large call.dimension

theorem repaired_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToRepaired C c δ) : Claim :=
  return_conditional hC hc hc' hδ hδ' forward.toReturn

end FourTerm
