module

public import FourTermBound.DVDOAcross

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

lemma tiny_row {m : ℕ} {u v : Fin m → ℝ} (hb : 100 ≤ b) (hm : (m:ℝ) ≤ b)
    (hu : ∀ i, |u i| ≤ exp (b^12)) (hv : ∀ i, |v i| ≤ exp (-(b^90))) :
    |(∏ i, (u i+v i))-(∏ i, u i)| ≤ exp (-(b^80)) := by
  have hp : 1 ≤ b := by linarith only [hb]
  have hh : 0 < b := by linarith only [hb]
  have h₁ : exp (-(b^90)) ≤ exp (b^12) :=
    exp_monotone (le_trans (neg_nonpos.mpr (by positivity)) (by positivity))
  have h₂ : exp (b^12)+exp (b^12) ≤ exp (b^13) := by
    rw [← two_mul]
    apply (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp (b^12) by linarith only [add_one_le_exp (b^12),one_le_pow₀ hp (n:=12)])
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [power_step hb (by decide : 12 < 13),one_le_pow₀ hp (n:=12)]
  have h₃ : ∀ i, |u i+v i| ≤ exp (b^13) := fun i =>
    (abs_add_le _ _).trans ((add_le_add (hu i) ((hv i).trans h₁)).trans h₂)
  apply (joint_move hb hm h₃
    (fun i => (hu i).trans (exp_monotone (pow_le_pow_right₀ hp (by decide : 12 ≤ 13))))
    (exp_pos (-(b^90))).le ?_).trans
  · rw [← exp_add,exp_le_exp]
    linarith only [power_step hb (by decide : 80 < 90),
      pow_le_pow_right₀ hp (by decide : 15 ≤ 80),one_le_pow₀ hp (n:=80)]
  intro i
  rw [add_sub_cancel_left,← mul_assoc]
  exact (hv i).trans (le_mul_of_one_le_left (exp_pos _).le
    (by linarith only [one_le_exp (show 0 ≤ b^13 by positivity)]))

lemma factor_volume (I : Box) (m : ℕ) (g : Fin I.n → ℝ) :
    (I.sites.card:ℝ)^m*(∏ i, g i) = ∏ i, ((I.H i:ℝ)^m*g i) := by
  rw [I.card,Nat.cast_prod,prod_mul_distrib,prod_pow]

theorem combine_events {n : ℕ} {u v : Fin n → ℝ} {P : Fin n → Prop} {r : ℝ}
    (he : ∀ i, u i = if P i then r * v i else 0) :
    (∏ i, u i) = if ∀ i, P i then r^n*(∏ i, v i) else 0 := by
  split_ifs with h
  · simp only [he,h,ite_true,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (by rw [he,ite_eq_right hi])

include call in
theorem spatial_formula (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hx : In (rows (combine x y)) A.box.sites) (h : passes D hj b x) (Z : Table I.n j) :
    ∃ ε : ℝ, |ε| ≤ exp (-(b^80)) ∧
      (I.sites.card:ℝ)^Fintype.card (Var j) * spatialProb (combine x y) Z =
        if ∀ i, Z i ∈ (linear (rows (combine x y))).range then
          ((linear (rows (combine x y))).range.index:ℝ)^I.n * (siteWeight hj x Z+ε)
        else 0 := by
  choose v hv he using fun i => row_estimate call hb hx h i (Z i)
  let u (i) := rowDensity hj x i (FiberSum.target (I.H i) (Z i))
  have hs : ∀ i, |v i| ≤ exp (-(b^90)) := fun i => (hv i).trans (row_budget call A hb hE)
  have hu : ∀ i, |u i| ≤ exp (b^12) := fun i => row_cap call hb hx h i _
  refine ⟨(∏ i, (u i+v i))-(∏ i, u i),tiny_row (A.big.trans hb) (call.dimension.trans hb) hu hs,?_⟩
  rw [spatialProb,factor_volume,combine_events he]
  change _ = if _ then _ * ((∏ i, u i)+_) else 0
  rw [add_sub_cancel]

end LiftLaw
end DN
end FourTerm
