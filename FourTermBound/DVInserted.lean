module

public import FourTermBound.DVAngleAction

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {m : ℕ} {D : DJ.Expansion F (b^2)}
abbrev Pair (d k : ℕ) := Vec d × Vec k

/-- A family of group formulas on a real torus of inserted variables.
The first matching step will provide these formulas on the sample points. -/
structure Inserted (F : Test d k) (H : AddSubgroup (Vec k))
    (s : Finset β) (r : ℝ) (m : ℕ) where
  cost : ℝ
  large : 100 ≤ cost
  room : exp (-(cost/2)) ≤ r
  size : (m:ℝ) ≤ cost
  formula : β → Vec m → Pair d k
  period : ∀ i ∈ s, ∀ z (u : Pt m),
    (projected F H).read (formula i (z+asReal u)) = (projected F H).read (formula i z)
  motion : ∀ i ∈ s, ∀ z w ε, 0 ≤ ε → Bounded (z-w) ε →
    |(projected F H).read (formula i z) - (projected F H).read (formula i w)| ≤ exp cost * ε

def torus (m : ℕ) : Law 0 m where
  Ω := 0
  alternating := by simp

namespace Inserted
variable {H : AddSubgroup (Vec k)} (T : Inserted F H s r m)

def value (i : β) (z : Vec m) :=
  if i ∈ s then (projected F H).read (T.formula i z) else 0

def test (i : β) : Test 0 m where
  G := torus m
  F _ := T.value i
  cap _ z := by
    unfold value
    split
    · exact Test.read_cap _ _
    constructor <;> norm_num
  invariant x z u v := by
    have he : (torus m).cross x (asReal u) = 0 := by ext; simp [Law.cross]
    rw [he,add_zero]
    unfold value
    split
    · exact T.period i (by assumption) z v
    rfl

lemma apply {i : β} (hi : i ∈ s) (z : Vec m) :
    (T.test i).F 0 z = (projected F H).read (T.formula i z) :=
  ite_eq_left hi

lemma data {i : β} (hi : i ∈ s) : Data (T.test i) T.cost := by
  have hb := T.large
  refine ⟨by linarith only [hb],by rw [Nat.cast_zero]; linarith only [hb],
    T.size,fun _ j _ => j.elim0,?_⟩
  intro x y z w ε he _ _ _ _ _ hz
  change |(T.test i).F 0 z - (T.test i).F 0 w| ≤ _
  rw [T.apply hi,T.apply hi]
  exact T.motion i hi _ _ _ he hz

def core (a : β → ℝ) (θ : β → Vec m) :=
  residualSpace T.cost s a T.test θ

def matched (a : β → ℝ) (θ φ : β → Vec m) :=
  ∀ i ∈ s, ∀ u ∈ important T.cost s a T.test θ, rowValue u (φ i) = rowValue u (θ i)

lemma subtract {θ φ : β → Vec m} (h : T.matched a θ φ) :
    ∀ i ∈ s, φ i - θ i ∈ T.core a θ := by
  intro i hi j hj
  apply add_right_cancel (b:=rowValue j (θ i))
  rw [← char_add,sub_add_cancel,zero_add,h i hi j hj]

end Inserted

end Signal
end FourTerm
