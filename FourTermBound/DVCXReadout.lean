module

public import FourTermBound.DVCXInputs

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


/-- After subtracting the adjustment from the listed coefficients, all
external observations factor through the same residual Q. -/
structure Readout (R : RealSection O) (M : Modular O) where
  b : ℕ
  Q : Vec R.ℓ → Vec b
  A : Fin k → Vec O.a
  measurable : Measurable Q
  F : Fixed M → Trial O.a b
  allowed : ∀ e, Allowed (F e)
  reads : ∀ e, R.Reads M A Q e (F e)

variable {R : RealSection O}

namespace Readout
variable (W : Readout R M)

def original (e : Fixed M) := rawTrial R.fiber W.Q (W.F e)
def changed (e : Fixed M) := smoothTrial R.law R.out W.Q (radius (B p)) (W.F e)

def contrast (e : Fixed M) (y : Vec O.a) := W.original e y - W.changed e y

def variation := diff R.law R.out R.fiber W.Q (radius (B p))

lemma at_site (hK : Disintegrates R.law R.out R.fiber) (e : Fixed M) :
    W.contrast e (O.real e.1) =
      R.raw M e.1 e.2.1 e.2.2.1 e.2.2.2 -
      mix M R.law (R.adjusted M W.A) e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  rw [contrast,original,changed,R.read_before M W.A W.Q e _ (W.reads e) hK,
    R.read_after M W.A W.Q e _ (W.reads e)]

lemma compares (hK : Disintegrates R.law R.out R.fiber)
    {D : Vec O.a → ℝ} (hd : ∀ e ∈ R.used M, ∀ y, |W.contrast e y| ≤ D y) :
    R.Compares M W.A D := by
  intro i hi ha ho hw u hu v hv r hr
  have h := hd _ (R.mem_used M i hi ha ho hw u hu v hv r hr) (O.real i)
  rw [W.at_site hK (i,u,v,r)] at h
  exact h

end Readout
end DT
end FourTerm
