module

public import FourTermBound.DVSamplingInputs
public import FourTermBound.DVSampleContact
public import FourTermBound.DVBothShifts

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS

open LiftLaw LiftLaw.ScalarWeight Segment
namespace Atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

def Contacts (S : Atlas p w U) (call : Call p C δ w t I f U) :=
  ∀ᵐ y ∂(S.actualDensities call).ν, contacts (S.draw call y)

lemma with_contacts (h : S.Contacts call) : S.Factored call :=
  h.mono fun _ hh => hh.sufficient

end Atlas
end DN

/-- Constrained sample matching in the coordinates of the original
group at the two sets of significant frequencies. -/
def SampleContacts (C : ℕ) (δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d)
    (call : Call p C δ w t I f U), ((DL.selected p w U.W).atlas call).Contacts call

variable {C D : ℕ} {c δ : ℝ}

lemma SampleContacts.factors (h : SampleContacts C δ) : SampleFactors C δ := by
  intro p w t I f d U call
  exact ((DL.selected p w U.W).atlas call).with_contacts call (h p w t I f d U call)

theorem contact_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dh : DI.Sample.Exchange D) (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  sampling_conditional h hc hc' hδ hd dc dh df ds.factors

end FourTerm
