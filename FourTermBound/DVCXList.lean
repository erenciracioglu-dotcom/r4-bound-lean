module

public import FourTermBound.DVCXModel
public import FourTermBound.DVCXBill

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


/-- Quadratic outputs and the coefficient list in DT §3. Entries with
zero Hessian are kept unchanged, including every mixed coefficient. -/
structure Listed (R : RealSection O) (M : Modular O) where
  b : ℕ
  bound : b ≤ (m+k)*(1+I.n+32+(S.n+S.s))
  size : R.ℓ ≤ vars p I.n O.a (S.n+S.s)
  uniform : R.law = cubeLaw R.ℓ
  primary : Fin O.a → Form R.ℓ
  extra : Fin b → Form R.ℓ
  out : R.out = values primary
  pairs : CX.Blocks primary (realPairs p) (exp (-(5*B p)))
  small : ∀ i j l, |(extra i).H j l| ≤ hessianPrice p
  central : Fin k → Fin b
  decode : Fixed M → Vec b → ℝ
  measurable : ∀ e, Measurable (decode e)
  unit : ∀ e x, |decode e x| ≤ 1
  shift : ∀ e z h, (∀ i, (extra i).H = 0 → h i = 0) →
    decode e (values extra z + h) = R.sample M e z (fun j => h (central j))

variable {R : RealSection O}

namespace Listed
variable (L : Listed R M) (D : Fin L.b → Vec O.a)

def read (e : Fixed M) : Trial O.a L.b := fun q => L.decode e (q.2 + mat D q.1)

lemma allowed (e : Fixed M) : Allowed (L.read D e) :=
  ⟨(L.measurable e).comp (measurable_snd.add ((meas_mat D).comp measurable_fst)),
    fun _ => L.unit _ _⟩

def placed (D : Fin L.b → Vec O.a) : Fin k → Vec O.a := fun i => D (L.central i)

lemma fit (h : ∀ i, (L.extra i).H = 0 → D i = 0) (e : Fixed M) :
    R.Reads M (L.placed D) (values (correct L.primary L.extra D)) e (L.read D e) := by
  intro y z
  rw [read,values_correct,← L.out,show values L.extra z - mat D (R.out z) + mat D y =
      values L.extra z + mat D (y - R.out z) by rw [mat_sub]; abel]
  apply L.shift
  intro i hi
  simp [mat,h i hi]

def readout (h : ∀ i, (L.extra i).H = 0 → D i = 0) : Readout R M where
  b := L.b
  Q := values (correct L.primary L.extra D)
  A := L.placed D
  measurable := meas_values _
  F := L.read D
  allowed := L.allowed D
  reads := L.fit D h

end Listed
end DT
end FourTerm
