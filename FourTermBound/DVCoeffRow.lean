module

public import FourTermBound.DVMonomialMatrix
public import FourTermBound.DVOffsetProfile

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

open Matrix Cubes Cubes.Count FiberSum FiberSum.Split FiberSum.LinearMesh DM
variable {j : ℕ} {Y : ℝ}

/-- One continuous or large integer output, on exactly the variables
whose coefficients are random. A purely long row can have fewer variables. -/
structure CoeffRow (p n : ℕ) where
  side : Fin n → ℕ
  positive : ∀ i, 0 < side i
  pair : Fin (realPairs p) → Bool → Fin n
  lengths : ∀ i k, side (pair i k) = T p

namespace CoeffRow
variable (R : CoeffRow p n) {X X' : Table n j} {e : Moving j × Bool → Fin n}

def extent : Var n → ℝ
  | none => 1
  | some i => R.side i

def length (m : Mono n) := R.extent m.val.1 * R.extent m.val.2

def designated (m : Mono n) :=
  ∃ r, m = mon (some (R.pair r false)) (some (R.pair r true))

def prominent (m : Mono n) := m = mon none none ∨ R.designated m

def amount (m : Mono n) := if R.prominent m then (1:ℝ) else sigma p
def unit (Y : ℝ) (m : Mono n) := Y*R.amount m/R.length m

def center (m : Mono n) := if R.designated m then exp (-B p) else 0
def half (m : Mono n) := if m=mon none none then exp (-B p)
  else if R.designated m then exp (-B p)/4 else 1

def atoms (Y : ℝ) (m : Mono n) :=
  Offset.weight (R.unit Y m) (R.unit Y m*R.center m) (R.unit Y m*R.half m)
def realBump (m : Mono n) := Offset.bump (R.center m) (R.half m)

lemma extent_pos (u : Var n) : 0 < R.extent u := by
  cases u with
  | none => exact one_pos
  | some i => exact Nat.cast_pos.mpr (R.positive i)

lemma length_pos (m : Mono n) : 0 < R.length m := mul_pos (R.extent_pos _) (R.extent_pos _)

lemma length_mon (s t : Var n) : R.length (mon s t) = R.extent s * R.extent t := by
  unfold length
  rcases mon_cases s t with h|h <;> rw [h]
  exact mul_comm _ _

lemma at_root : ¬ R.designated (mon none none) := by
  rintro ⟨r,h⟩
  rcases mon_eq h with ⟨h,_⟩|⟨h,_⟩ <;> contradiction

lemma unit_root (Y : ℝ) : R.unit Y (mon none none) = Y := by
  simp [unit,amount,prominent,R.length_mon,extent]

lemma pair_unit (Y : ℝ) {m : Mono n} (hm : R.designated m) : R.unit Y m = Y/(T p:ℝ)^2 := by
  have hp : R.prominent m := Or.inr hm
  rw [unit,amount,ite_eq_left hp,mul_one]
  obtain ⟨r,rfl⟩ := hm
  rw [length_mon,extent,extent,R.lengths,R.lengths,sq]

def Fits (X : Table n j) := ∀ i u, |(X i u:ℝ)| ≤ R.side i
def Fixed (X X' : Table n j) := ∀ r k, X (R.pair r k) = X' (R.pair r k)
def Chosen (e : Moving j × Bool → Fin n) := ∀ t, ∃ r, ∀ k, e (t,k) = R.pair r k

lemma marked (hc : R.Chosen e) (t : Moving j) : R.designated (tag e (location t)) := by
  obtain ⟨r,hr⟩ := hc t
  exact ⟨r,by rw [tag_location,hr,hr]⟩

end CoeffRow
end DN
end FourTerm
