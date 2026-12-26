module

public import FourTermBound.DVDOSingle
public import FourTermBound.DVHatCubes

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

lemma vertex_norm (Z : Table I.n j) (s : Face j) (i : Fin I.n) :
    normalized I (site (I:=I) Z s) i = (atFace (Z i) s:ℝ)/I.H i := by
  rw [site,normalized,face_eq]

lemma target_move (hr : 0 ≤ r)
    (hz : ∀ s i, |normalized I (site (I:=I) Z s) i-normalized I (site (I:=I) Z' s) i| ≤ r)
    (i : Fin I.n) (k : Var j) :
    |FiberSum.target (I.H i) (Z i) k-FiberSum.target (I.H i) (Z' i) k| ≤ 2*r := by
  simp only [vertex_norm] at hz
  have hh := hz ∅ i
  simp only [atFace,sum_empty,add_zero] at hh
  cases k with
  | none => exact hh.trans (by linarith only [hr])
  | some k =>
    have hs := hz {k} i
    simp only [atFace,sum_singleton,Int.cast_add,add_div] at hs
    rw [FiberSum.target,FiberSum.target,abs_le]
    rw [abs_le] at hs hh
    constructor <;> linarith only [hs.1,hs.2,hh.1,hh.2]

lemma joint_move {m : ℕ} {u v : Fin m → ℝ} (hb : 100 ≤ b) (hm : (m:ℝ) ≤ b)
    (hu : ∀ i, |u i| ≤ exp (b^13)) (hv : ∀ i, |v i| ≤ exp (b^13))
    (hr : 0 ≤ r) (he : ∀ i, |u i-v i| ≤ exp (b^13)*(2*r)) :
    |(∏ i, u i)-(∏ i, v i)| ≤ exp (b^15)*r := by
  apply (FiberSum.prod_move (u:=univ) (by positivity)
    (fun i _ => hu i) (fun i _ => hv i) (fun i _ => he i)).trans
  rw [card_univ,Fintype.card_fin,← mul_assoc,mul_right_comm (m:ℝ) _ 2]
  apply mul_le_mul_of_nonneg_right _ hr
  apply (mul_le_mul_of_nonneg_right (show (m:ℝ)*2 ≤ exp (2*b) by
    linarith only [hm,add_one_le_exp (2*b)]) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have ht : (m:ℝ)*b^13 ≤ b^14 := by
    rw [show b^14=b*b^13 by ring]
    exact mul_le_mul_of_nonneg_right hm (pow_nonneg (by linarith only [hb]) _)
  have hp := power_step hb (by decide : 1 < 14)
  rw [pow_one] at hp
  linarith only [ht,hp,hb,power_step hb (by decide : 14 < 15)]

include call in
theorem weight_lip (hb : B p ≤ b) (hx : In (rows (combine x y)) A.box.sites)
    (h : passes D hj b x) (hr : 0 ≤ r)
    (hz : ∀ s i, |normalized I (site (I:=I) Z s) i-normalized I (site (I:=I) Z' s) i| ≤ r) :
    |siteWeight hj x Z-siteWeight hj x Z'| ≤ exp (b^15)*r := by
  have hh : 1 ≤ b := by linarith only [hb,A.big]
  have hu := exp_monotone (pow_le_pow_right₀ hh (by decide : 12 ≤ 13))
  exact joint_move (A.big.trans hb) (call.dimension.trans hb)
    (fun i => (row_cap call hb hx h _ _).trans hu) (fun i => (row_cap call hb hx h _ _).trans hu)
    hr (fun i => row_lip call hb hx h i (by positivity) (target_move hr hz i))

end LiftLaw
end DN
end FourTerm
