module

public import FourTermBound.DVDOFixLong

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

namespace LiftLaw
open Cubes Cubes.Count
variable (H : LiftLaw A) (call : Call p C δ w t I f U) {j : ℕ}
  {X : Cubes.Data A.total j}
variable {g : Face j → Pt I.n → ℂ} {V : Progressions A.total}
  {D : Products p A.a (DS.rest p A.a)}

def spatialBox (I : Box) : Progressions I.n where
  base := 0
  step := 1
  positive := by decide
  len := I.H
  nonempty := I.pos

lemma spatial_set (I : Box) : (spatialBox I).support = I.sites := by
  simp [spatialBox,Progressions.support,Box.sites]

def height (A : Chart p w U) (x : Pt I.n) (i : Fin d) :=
  nearest ((U.C i).eval x - A.b i)

def error (A : Chart p w U) (x : Pt I.n) (i : Fin d) :=
  residual ((U.C i).eval x - A.b i)

def normalizedError (A : Chart p w U) (x : Pt I.n) (i : Fin d) :=
  error A x i / chartWidth (B p) w

def matchesAt (A : Chart p w U) (q : ℕ) (x y : Pt I.n) :=
  (∀ i, (x i:ZMod q) = y i) ∧ (∀ i, (height A x i:ZMod q) = height A y i)

/-- The attained-coordinate version of the site twists in DO (2).
The Lipschitz test includes pairs crossing the cutoff. -/
def Twist (A : Chart p w U) (r : ℝ) (τ : Pt I.n → ℂ) :=
  (∀ x ∈ I.sites, ‖τ x‖ ≤ 1) ∧ ((∀ x ∈ I.sites, τ x = 1) ∨
    ((∀ x ∈ I.sites, τ x ≠ 0 → ∀ i, |error A x i| ≤ chartWidth (B p) w) ∧
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp r ∧
      ∀ x ∈ I.sites, ∀ y ∈ I.sites, matchesAt A q x y →
        ∀ h : ℝ, 0 ≤ h → (∀ i, |normalized I x i - normalized I y i| ≤ h) →
        (∀ i, |normalizedError A x i - normalizedError A y i| ≤ h) →
        ‖τ x - τ y‖ ≤ exp r*h))

lemma Twist.one (A : Chart p w U) (r : ℝ) : Twist A r (fun _ => 1) :=
  ⟨fun _ _ => norm_one.le,Or.inl fun _ _ => rfl⟩

def spatialScore (I : Box) (g τ : Face j → Pt I.n → ℂ) :=
  cavg (cubes j (spatialBox I)) fun X =>
    ∏ s, (g s (Cubes.point (rows X) s) * τ s (Cubes.point (rows X) s))

def Tests (A : Chart p w U) (j : ℕ) (b : ℝ) (g : Face j → Pt I.n → ℂ) (r : ℝ) :=
  ∀ τ : Face j → Pt I.n → ℂ, (∀ s, Twist A (b^60) (τ s)) → ‖spatialScore I g τ‖ ≤ r

lemma Tests.nn {r : ℝ} (h : Tests A j b g r) : 0 ≤ r :=
  (norm_nonneg _).trans (h (fun _ _ => 1) (fun _ => Twist.one A _))

def Comparison (H : LiftLaw A) (call : Call p C δ w t I f U) (b : ℝ) :=
  ∀ j : ℕ, j ≤ 3 → ∀ V, DI.Slice b A.box V →
  ∀ g : Face j → Pt I.n → ℂ, (∀ s x, ‖g s x‖ ≤ 1) →
  ∀ r, Tests A j b g r → ‖H.score call V g‖ ≤ exp (-b) + exp (b^60)*r

end LiftLaw
end DN
end FourTerm
