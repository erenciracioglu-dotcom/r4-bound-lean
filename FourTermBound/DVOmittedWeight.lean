module

public import FourTermBound.DVOmittedRead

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
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

variable {o : Fin A.o} {z z' : Pt I.n}

def omittedMass (A : Chart p w U) (Z : Table I.n j) (o : Fin A.o) :=
  if integerWord A (A.O o) Z = 0 then A.N o ^ Fintype.card (Pos j) else 0

lemma omitted_mass_cap (hb : B p ≤ b) (hj : j ≤ 3) (Z : Table I.n j) (o : Fin A.o) :
    |omittedMass A Z o| ≤ exp (b^2) := by
  rw [omittedMass]
  split
  · rw [abs_of_pos (pow_pos (A.omitted _).1 _)]
    exact omitted_cap hb hj o
  rw [abs_zero]
  exact (exp_pos _).le

lemma discrete_gap {u v : Pos j → ℤ} {s : ℝ} (h : u ≠ v)
    (he : ∀ k, |(u k:ℝ) - v k| ≤ s) : 1 ≤ s := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  apply le_trans _ (he k)
  have hp : 0 < |u k-v k| := abs_pos.mpr (sub_ne_zero.mpr hk)
  have hi : 1 ≤ |u k-v k| := by omega
  exact_mod_cast hi

lemma omitted_mass_lip (hb : B p ≤ b) (hj : j ≤ 3) (hz : Z ∈ siteCubes I j) (hn : Near A Z)
    (hz' : Z' ∈ siteCubes I j) (hn' : Near A Z') (hr : 0 ≤ r) (hm : Move A Z Z' r)
    (o : Fin A.o) : |omittedMass A Z o - omittedMass A Z' o| ≤ exp (b^13)*r := by
  by_cases he : integerWord A (A.O o) Z = integerWord A (A.O o) Z'
  · simp only [omittedMass,he,sub_self,abs_zero]
    exact mul_nonneg (exp_pos _).le hr
  have hh := discrete_gap he (omitted_move hb hj hz hn hz' hn' hr hm o)
  apply (abs_sub _ _).trans
  apply (add_le_add (omitted_mass_cap hb hj Z o) (omitted_mass_cap hb hj Z' o)).trans
  apply (shift_cost (A.big.trans hb) (by decide : 2 < 3)).trans
  apply (le_mul_of_one_le_right (exp_pos _).le hh).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (two_cost (A.big.trans hb) (by decide) (by decide)) hr

end LiftLaw
end DN
end FourTerm
