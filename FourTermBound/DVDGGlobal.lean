module

public import FourTermBound.DVDGCenterBox
public import FourTermBound.DVDGCube

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m d k D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {P : DI.Sample.Path n J.n} {w : Pt n → ℝ} {F : Test d k}
  {a : Pt J.n → ℂ} {R : Rule (DI.Sample.Path n J.n)}


variable {W H : Padded I → ℝ} {Q : QuadSeries I.n}
attribute [local irreducible] npowRec

def onGroup (W : Padded I → ℝ) : Padded I → ℂ := fun x => W x

def Term.eval (T : Term n) (x : Pt n) : ℝ := T.g.test T.F x

/-- Single-test inverse estimate at the padded box, before sampling.
There is no list or path in this hypothesis. -/
def Inverse (D : ℕ) : Prop :=
  ∀ (I : Box) (b : ℝ), 100 ≤ b → (D:ℝ) ≤ b → 0 < I.n → (I.n:ℝ) ≤ b →
    I.Long (b^200000) → ∀ W : Padded I → ℝ, (∀ x, |W x| ≤ 1) →
      exp (-(b^40)) < (pairing I).cube (onGroup W) →
      ∃ T : Term I.n, Data T.F (b^280) ∧
        exp (-(b^280)) ≤ |avg univ fun x => W x * T.eval (unpad I x)|

structure Approx (I : Box) (b : ℝ) (W : Padded I → ℝ)
    (Q : QuadSeries I.n) (H : Padded I → ℝ) (E : Padded I → ℂ) : Prop where
  small : Q.Small (b^289)
  cap : ∀ x, |H x| ≤ 1
  cube : (pairing I).cube (onGroup H) ≤ exp (-(b^40))
  error : avg univ (fun x => ‖E x‖) ≤ exp (-(b^17))
  eqn : ∀ x, (W x:ℂ) - Q.approx (unpad I x) = exp (b^18) * onGroup H x + E x

def Ambient (D : ℕ) : Prop :=
  ∀ (I : Box) (b : ℝ), 100 ≤ b → (D:ℝ) ≤ b → 0 < I.n → (I.n:ℝ) ≤ b →
    I.Long (b^200000) → ∀ W : Padded I → ℝ, (∀ x, |W x| ≤ 1) →
      ∃ Q H E, Approx I b W Q H E

end DG
end FourTerm
