module

public import FourTermBound.DVPhaseRound

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Phase
variable {n k m d q : ℕ} {J : Box} {V : Progressions J.n} {b c L r : ℝ}
  {f : Pt J.n → ℝ} {a : Vec J.n} {i : Fin J.n}

variable {g : Fin m → Pt J.n → ℝ} (P : ∀ j, Parts J L (g j))

open Signal.Selection
variable (S : DK.Frame m)

variable {θ Y : Pt J.n → Vec m} {H : AddSubgroup (Vec k)}
  {F : Test d k} {X : Pt J.n → Vec d} {Z : Pt J.n → Vec k}
  {a₁ : Pt J.n → ℝ} {D : DJ.Expansion F (b^2)} {B : ℝ}
  {ok : (Pt J.n → Signal.Pair d k) → Prop}

def equation (θ Y : Pt J.n → Vec m) (j : Fin m) : Pt J.n → ℝ :=
  if j ∈ S.free then 0 else fun x => rowValue (S.M j) (θ x) + Y x j

def Paired (J : Box) (L : ℝ) (θ Y : Pt J.n → Vec m) :=
  ∀ j, j ∉ S.free → Strong J L (fun x => rowValue (S.M j) (θ x) + Y x j)

lemma solve (hL : 0 ≤ L) (ha : Coordinates θ) (hY : Coordinates Y)
    (h : Paired S J L θ Y) :
    Nonempty (∀ j, Parts J L (equation S θ Y j)) := by
  apply Nonempty.intro
  intro j
  apply Classical.choice
  unfold equation
  split
  · exact dummy hL
  exact parts ((ha.row _).add (hY j)) (h j (by assumption))

lemma agree (P : ∀ j, Parts J L (equation S θ Y j)) :
    agrees S J.sites θ Y (smooth P) (rational P) := by
  intro x _ j hj
  have h := decomposition P x j
  rw [equation,ite_eq_right hj] at h
  exact h

def middle (Y : Pt n → Vec m) (x : Pt n) := inverse S (-Y x)

theorem match_contact
    (W : Signal.Coordinates F (Signal.hidden D J.sites a₁ X Z) J.sites b B r m)
    (ht : ∀ i ∈ J.sites, Signal.equivalent F (Signal.hidden D J.sites a₁ X Z)
      (X i,Z i) (W.test.formula i (θ i)))
    (hb : Basis (rowsAt W.test a₁ θ) S)
    (P : ∀ j, Parts J L (equation S θ Y j))
    (ho : ∀ c : Vec m, Bounded c 1 →
       ok (W.reassemble (slowLift P S) (middle S Y) (fastLift P S) c)) :
    Signal.Contact b r F J.sites a₁ X Z ok :=
  contact W ht hb (agree S P) (l:=slowLift P S)
    (p:=fun _ => integerPart (g:=equation S θ Y) S) (fun _ _ => rfl) ho

lemma middle_affine {Y : Pt n → Vec m} (h : Coordinates Y) : Coordinates (middle S Y) :=
  h.neg.through (inverse S)

end Phase
end FourTerm
