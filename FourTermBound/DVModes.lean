module

public import FourTermBound.DVOrtho
public import FourTermBound.DVSpectrum

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

/-- A vertical Fourier coefficient including its smoothing weight. Its horizontal
argument lives on the whole covering group. -/
structure Mode (F : Test d k) (b : ℝ) (u : Pt k) (T : Vec d → ℂ) : Prop where
  small : smallRow u (exp (b^5))
  cap : ∀ x, ‖T x‖ ≤ 1
  law : ∀ x p, T (x + asReal p) = T x * wave (-rowValue u (F.G.cross x (asReal p)))
  lip : ∀ x y r, 0 ≤ r → Bounded x 3 → Bounded y 3 → Bounded (x-y) r →
    ‖T x - T y‖ ≤ exp b * r

structure Expansion (F : Test d k) (b : ℝ) where
  rows : Finset (Pt k)
  T : Pt k → Vec d → ℂ
  modes : ∀ u ∈ rows, Mode F b u (T u)
  count : (rows.card:ℝ) ≤ exp (b^6)
  approx : ∀ x z, ‖(F.F x z:ℂ) - ∑ u ∈ rows, T u x * wave (rowValue u z)‖ ≤ exp (-(b^4))

def Vertical (C : ℕ) : Prop :=
  ∀ (d k : ℕ) (F : Test d k) (b : ℝ), (C:ℝ) ≤ b → Data F b → Nonempty (Expansion F b)

def modeValue (g : Orbit n d k) (u : Pt k) (T : Vec d → ℂ) (x : Pt n) :=
  T (g.X x) * wave (rowValue u (g.Z x))

def coeff (R : Blocks n a l) (U : Progressions n) (g : Orbit n d k) (M : Fin a → ℕ)
    (u : Pt k) (T : Vec d → ℂ) (m : Pt a) :=
  cavg U.support fun t => modeValue g u T t * wave (rowValue (R.products t) (freq M m))

def term (R : Blocks n a l) (U : Progressions n) (g : Orbit n d k) (M : Fin a → ℕ)
    (u : Pt k) (T : Vec d → ℂ) (z : Pt a) (Z : Vec k) (m : Pt a) :=
  coeff R U g M u T m * wave (rowValue u Z - rowValue z (freq M m))

lemma coeff_cap {u : Pt k} {T : Vec d → ℂ} (h : Mode F b u T) (m : Pt a) :
    ‖coeff R U g M u T m‖ ≤ 1 := by
  apply cavg.norm_le U.present
  intro x _
  simpa only [modeValue,norm_mul,wave.norm,mul_one] using h.cap (g.X x)

def Counting (C : ℕ) : Prop :=
  ∀ (n a l d k : ℕ) (b : ℝ) (R : Blocks n a l) (U : Progressions n)
    (F : Test d k) (g : Orbit n d k) (N : Vec a) (M : Fin a → ℕ),
    0 < a → 0 < l → Input C b R U F N → Factors b N M →
    ∀ (u : Pt k) (T : Vec d → ℂ), Mode F b u T →
      Few (mesh M) (coeff R U g M u T) (b^10)

def transpose (A : Fin k → Vec a) (u : Pt k) : Vec a :=
  fun i => rowValue u fun j => A j i

def Aligned (N : Vec a) (b : ℝ) (q : ℕ) (A : Fin k → Vec a) (u : Pt k) (ν : Vec a) :=
  ∀ i, ∃ p : ℤ, |ν i - transpose A u i - p/q| ≤ exp (b^149) / N i^2

def Modulus (C : ℕ) : Prop :=
  ∀ (n a l d k : ℕ) (b : ℝ) (R : Blocks n a l) (U : Progressions n)
    (F : Test d k) (g : Orbit n d k) (N : Vec a) (M : Fin a → ℕ),
    0 < a → 0 < l → Input C b R U F N → Factors b N M →
    ∀ (E : Expansion F b),
    ∃ (q : ℕ) (A : Fin k → Vec a), 0 < q ∧ (q:ℝ) ≤ exp (b^150) ∧
      ∀ u ∈ E.rows, ∀ m ∈ above (mesh M) (coeff R U g M u (E.T u)) (b^12),
        Aligned N b q A u (freq M m)

end DJ
end FourTerm
