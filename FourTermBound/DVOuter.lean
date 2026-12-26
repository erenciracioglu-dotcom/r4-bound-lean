module

public import FourTermBound.DVCXSeparate
public import FourTermBound.DVCXUse
public import FourTermBound.DVReadContinuous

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


/-- The real labels left free in DT, and the number of external labels
(spatial real coordinates and retained short labels). -/
def outside (S : Setup p w U m k) := I.n+32+(S.n+S.s)

structure RealOutputs (R : RealSection O) where
  size : R.ℓ ≤ vars p I.n O.a (S.n+S.s)
  uniform : R.law = cubeLaw R.ℓ
  primary : Fin O.a → Form R.ℓ
  out : R.out = values primary
  pairs : CX.Blocks primary (realPairs p) (exp (-(5*B p)))

/-- Polynomial dependence in DS (2) after affine reindexing and
substitution for the spatial coordinates. Bounds on the actual labels
are only required where the solved spatial variables are valid. -/
structure Outer (R : RealSection O) (M : Modular O) where
  args : Fixed M → Vec (outside S)
  X : Fin m → Form (R.ℓ + outside S)
  Z : Fin k → Form (R.ℓ + outside S)
  affine : ∀ i, (X i).H = 0
  matchX : ∀ e x, (R.leftAt M e x).1 = values X (Fin.append x (args e))
  matchZ : ∀ e x, (R.leftAt M e x).2 = values Z (Fin.append x (args e))
  hh : ∀ i j l, |(Z i).front.H j l| ≤ hessianPrice p
  smallX : ∀ e ∈ R.used M, ∀ x, UnitBox x → Bounded (R.leftAt M e x).1 (hessianPrice p)
  smallZ : ∀ e ∈ R.used M, ∀ x, UnitBox x → Bounded (R.leftAt M e x).2 (hessianPrice p)

end DT
end FourTerm
