module

public import FourTermBound.DVProjectionCut
public import FourTermBound.DVChannelApprox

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

abbrev Part (A : Chart p w U) (j : ℕ) := Unit ⊕ (Face j × Fin d) ⊕ Fin A.o ⊕ Fin A.a

def jacobianScale (A : Chart p w U) (j : ℕ) := A.μ⁻¹ ^ Fintype.card (Pos j)

def pieces (A : Chart p w U) (Z : Table I.n j) (L : Vec A.a) : Part A j → ℝ :=
  Sum.elim (fun _ => jacobianScale A j) (Sum.elim (vertexCut A Z) (Sum.elim (omittedMass A Z) L))

def assembled (A : Chart p w U) (Z : Table I.n j) (L : Vec A.a) :=
  ∏ u, pieces A Z L u

lemma factors_eq (A : Chart p w U) (Z : Table I.n j) (L : Vec A.a) :
    assembled A Z L = jacobianScale A j * ((∏ v, vertexCut A Z v) *
      ((∏ o, omittedMass A Z o) * ∏ i, L i)) := by
  simp [assembled,Fintype.prod_sum_type,pieces]

include call in
lemma parts_count (A : Chart p w U) (hb : B p ≤ b) (hj : j ≤ 3) :
    (Fintype.card (Part A j):ℝ) ≤ b^2 := by
  have ht : Fintype.card (Face j) ≤ 8 := by interval_cases j <;> decide
  have ha : A.o+A.a ≤ d := by have := A.dims;omega
  have hh : Fintype.card (Part A j) ≤ 1+9*d := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_unit,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have := Nat.mul_le_mul_right d ht
    omega
  apply (Nat.cast_le.mpr hh).trans
  push_cast
  have h2 := power_step (A.big.trans hb) (by decide : 1 < 2)
  rw [pow_one] at h2
  linarith only [h2,A.big,hb,call.capacity]

lemma jacobianScale_cap (hb : B p ≤ b) (hj : j ≤ 3) (hm : exp (-(b^6)) ≤ A.μ) :
    |jacobianScale A j| ≤ exp (b^7) := by
  have hp := (exp_pos _).trans_le hm
  have hi : A.μ⁻¹ ≤ exp (b^6) := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (exp_pos _) hm).trans_eq (by rw [one_div,exp_neg,inv_inv])
  rw [jacobianScale,abs_of_pos (pow_pos (inv_pos.mpr hp) _)]
  apply (pow_le_pow_left₀ (inv_pos.mpr hp).le hi _).trans
  rw [← exp_nat_mul,exp_le_exp]
  have ht : (Fintype.card (Pos j):ℝ) ≤ 7 := by
    exact_mod_cast (show Fintype.card (Pos j) ≤ 7 by interval_cases j <;> decide)
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ b^6 by positivity),
    power_step (A.big.trans hb) (by decide : 6 < 7),show 0 ≤ b^6 by positivity]

lemma pieces_cap (hb : B p ≤ b) (hj : j ≤ 3) (hm : exp (-(b^6)) ≤ A.μ)
    {L : Vec A.a} (hl : ∀ i, |L i| ≤ exp (b^10)) (Z : Table I.n j) (u) :
    |pieces A Z L u| ≤ exp (b^13) := by
  have hh := A.big.trans hb
  rcases u with _|u|o|i
  · exact (jacobianScale_cap hb hj hm).trans (increase hh (m:=13) (by decide))
  · change |trim (normalizedError A (site (I:=I) Z u.1) u.2)| ≤ exp (b^13)
    rw [abs_of_nonneg (trim_range _).1]
    exact (trim_range _).2.trans (one_le_exp (pow_nonneg (by linarith only [hh]) _))
  · exact (omitted_mass_cap hb hj Z o).trans (increase hh (m:=13) (by decide))
  exact (hl i).trans (increase hh (m:=13) (by decide))

include call in
lemma assembled_support {L : Vec A.a} (hc : assembled A Z L ≠ 0) :
    ∀ s, innerSite A (site (I:=I) Z s) := by
  apply cut_small call
  intro v hv
  exact hc (prod_eq_zero (mem_univ (.inr (.inl v) : Part A j)) hv)

include call in
lemma assembled_near {L : Vec A.a} (hc : assembled A Z L ≠ 0) : Near A Z := by
  intro s i
  have hh := assembled_support call hc s i
  exact hh.trans (half_le_self (mul_pos (exp_pos _) call.width).le)

end LiftLaw
end DN
end FourTerm
