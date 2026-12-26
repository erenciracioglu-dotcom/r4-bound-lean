module

public import FourTermBound.DVDRBlocks
public import FourTermBound.DVDRProductLaw
public import FourTermBound.DVExplicit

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

/-- Unsolved product pairs with the spatial pivots fixed. All real
output measures are constructed from these coefficients. -/
structure RawReal (O : Outputs S) where
  walls : Walls I.n (B p)
  det : ℝ
  det_cap : 0 ≤ det ∧ det ≤ exp (B p^13)
  ℓ : ℕ
  size : ℓ ≤ vars p I.n O.a (S.n+S.s)
  D : DR.Pairs O.a (realPairs p) ℓ (exp (-(5*B p)))
  left : Vec ℓ → Pt S.s → Joint I.n S.n m k
  middle : Pt S.s → Joint I.n S.n m k

structure RealSize (p a : ℕ) : Prop where
  large : 100 ≤ B p
  small : (a:ℝ) ≤ B p
  many : a+3 ≤ realPairs p

lemma enough_pairs (call : Call p C δ w t I f U) (O : Outputs S)
    (hg : GroupSize C t m k) : RealSize p O.a := by
  have hh := O.dims
  exact ⟨call.forecast.large,(Nat.cast_le.mpr (show O.a ≤ d by omega)).trans call.capacity,
    real_many call O hg⟩

lemma RealSize.two {a : ℕ} (h : RealSize p a) : 2 ≤ realPairs p := by
  have := h.many
  omega

lemma RealSize.unit {a : ℕ} (h : RealSize p a) : exp (-(5*B p)) ≤ 1 :=
  exp_le_one_iff.mpr (by linarith only [h.large])

namespace RawReal
variable (W : RawReal O) (h : RealSize p O.a)

def real (W : RawReal O) (h : RealSize p O.a) : RealSection O where
  walls := W.walls
  det := W.det
  det_cap := W.det_cap
  ℓ := W.ℓ
  law := cubeLaw W.ℓ
  prob := inferInstance
  out := W.D.out
  fiber := W.D.law h.two
  finite := W.D.finite h.two (exp_pos _) h.unit h.many
  mass y := (W.D.mass h.two (exp_pos _) h.unit h.many y).trans
    (moment_price h.large h.small (real_pairs_B h.large))
  left := W.left
  middle := W.middle

def outputs : RealOutputs (W.real h) where
  size := W.size
  uniform := rfl
  primary := W.D.forms
  out := W.D.values_forms
  pairs := W.D.blocks

def expl : Expl (W.real h) :=
  W.D.explicit h.two (exp_pos _) h.unit h.many

lemma fiber_lip : (W.real h).FiberLip := by
  exact version_lip h.large h.small ((W.expl h).toDisplay.version (exp_pos _) h.unit h.many
    (moment_price h.large h.small (real_pairs_B h.large)))

end RawReal
end DT
end FourTerm
