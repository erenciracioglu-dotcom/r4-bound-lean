module

public import FourTermBound.DVDAInteger
public import FourTermBound.DVDAReadout

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped Pointwise
namespace DG.Model
open Derivatives
variable {I : Box} {t b : ℝ} {k d m n : ℕ} {f : Padded I → ℂ}
  {A U : Finset (Padded I × Padded I)}

variable {S T : Finset (PairInt I.n)} {p q : PairInt I.n}

open Matrix Progression
attribute [local instance 2100] classicalPad
attribute [local irreducible] npowRec

def array (V R : Matrix (Fin d) (Fin n) ℤ) (v : Pt d) : PairInt n :=
  (vecMul v V,vecMul v R)

/-- Integer-box conclusion after shrinking each side to allow a sixteenfold dilation. -/
structure InFour (Z : Finset (PairInt n)) (b : ℝ) (V R : Matrix (Fin d) (Fin n) ℤ)
    (M : Fin d → ℕ) : Prop where
  rank : (d:ℝ) ≤ b^125
  pos : ∀ i, 0 < M i
  proper : Set.InjOn (array V R) (box M 16)
  inside : ∀ v ∈ box M 16, array V R v ∈ 2 • Z - 2 • Z
  size : (Z.card:ℝ) ≤ exp (b^166)*(box M 1).card

def Contains (Z : Finset (PairInt n)) (b : ℝ) :=
  ∃ (d : ℕ) (V R : Matrix (Fin d) (Fin n) ℤ) (M : Fin d → ℕ), InFour Z b V R M

/-- DA for the rank and losses used in the padded inverse estimate. -/
def SmallDoubling (D : ℕ) : Prop :=
  ∀ (b : ℝ), 100 ≤ b → (D:ℝ) ≤ b → ∀ (n : ℕ), 0 < n → (n:ℝ) ≤ b →
    ∀ Z : Finset (PairInt n), Z.Nonempty →
      ((Z+Z).card:ℝ) ≤ exp (33000*b^40)*Z.card → Contains Z b

end DG.Model
end FourTerm
