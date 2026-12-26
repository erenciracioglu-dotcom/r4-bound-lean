module

public import FourTermBound.DVDDDefect

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

variable {l : ℕ} {K : ℝ}

/-- A set of coordinates on the first short span. Zero columns may pad
the system. The inverse bounds are in the scaled coordinates. -/
structure Coordinates (J : Box) (X : Line J.n d) (U : Submodule ℝ (Twin J.n d))
    (l : ℕ) (K L : ℝ) where
  time : Fin l → Pt J.n
  point : Fin l → Pt d
  size : Vec l
  pos : ∀ i, 0 < size i
  small : ∀ i, size i ≤ exp (-K)
  tube : ∀ i, Tube J X (lattice (time i) (point i)) (size i)
  read : Twin J.n d →ₗ[ℝ] Vec l
  recover : ∀ z ∈ U, (∑ i, read z i • lattice (time i) (point i)) = z
  scaled : ∀ z, ∀ s, 0 ≤ s → Tube J X z s → ∀ i, size i*|read z i| ≤ exp L*s
  denom : ∃ a : ℕ, 0 < a ∧ (a:ℝ) ≤ exp L ∧
    ∀ x p, ∃ y : Pt l, (a:ℝ) • read (lattice x p) = asReal y

def Entries (J : Box) (X : Line J.n d) (P : Bi (Twin J.n d)) (K B : ℝ) :=
  ∀ (x y : Pt J.n) (p r : Pt d) (s t : ℝ),
    0 < s → 0 < t → s ≤ exp (-K) → t ≤ exp (-K) →
    Tube J X (lattice x p) s → Tube J X (lattice y r) t →
    ∃ a : ℕ, 0 < a ∧ (a:ℝ) ≤ exp B ∧
      ∃ k : ℤ, |P (lattice x p) (lattice y r) - k/a| ≤ exp B * s * t

namespace Coordinates
variable (E : Coordinates J X U l K L)

def col (i : Fin l) := lattice (E.time i) (E.point i)

lemma expand (P : Bi (Twin J.n d)) (hz : z ∈ U) (hw : w ∈ U) :
    P z w = ∑ i, ∑ j, P (E.col i) (E.col j) * E.read z i * E.read w j := by
  calc
    _ = P (∑ i, E.read z i • E.col i) (∑ j, E.read w j • E.col j) :=
      congrArg₂ (fun a b => P a b) (E.recover z hz).symm (E.recover w hw).symm
    _ = _ := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring

def fit (C : Fin l → Vec l) : Bi (Twin J.n d) :=
  LinearMap.mk₂ ℝ (fun z w => array C (E.read z) (E.read w))
    (by intros; rw [map_add,map_add,LinearMap.add_apply])
    (by intros; rw [map_smul,map_smul,LinearMap.smul_apply])
    (by intros; rw [map_add,map_add])
    (by intros; rw [map_smul,map_smul])

lemma fit_at (C : Fin l → Vec l) (z w : Twin J.n d) :
    E.fit C z w = array C (E.read z) (E.read w) := rfl

end Coordinates

end DD
end FourTerm
