module

public import FourTermBound.DVSpatialFiber
public import FourTermBound.DVFromWeights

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

def ratio (I : Box) (j : ℕ) :=
  ((siteCubes I j).card:ℝ)/(I.sites.card:ℝ)^Fintype.card (Var j)

lemma ratio_pos (I : Box) (j : ℕ) : 0 < ratio I j := by
  have hh : 0 < (siteCubes I j).card := card_pos.mpr (Count.present _ _)
  have hi := I.card_pos
  unfold ratio
  positivity

lemma cube_side (I : Box) (j : ℕ) (i : Fin I.n) :
    ((choices j ((spatialBox I).axis i)).card:ℝ) ≤
      (3:ℝ)^(j+1)*(I.H i:ℝ)^(j+1) := by
  have he : (spatialBox I).axis i ⊆ Ico 0 (I.H i:ℤ) := by
    simp [spatialBox,Progressions.axis]
  apply (Nat.cast_le.mpr (card_le_card (choices_pool he j))).trans
  rw [pool_size,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by linarith only [show (1:ℝ) ≤ I.H i by exact_mod_cast I.pos i]) _

lemma ratio_bound (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) (hj : j ≤ 3) :
    ratio I j ≤ exp (b^2) := by
  have hi : 0 < (I.sites.card:ℝ) := by exact_mod_cast I.card_pos
  rw [ratio,div_le_iff₀ (pow_pos hi _),siteCubes,cubes,Fintype.card_piFinset,Nat.cast_prod]
  apply (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => cube_side I j i)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow,I.card,Nat.cast_prod,
    Fintype.card_option,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by norm_num) (show (3:ℝ) ≤ exp 3 by linarith only [add_one_le_exp 3])
      (j+1)) I.n).trans
  rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp,Nat.cast_add,Nat.cast_one]
  have h : (j:ℝ) ≤ 3 := by exact_mod_cast hj
  have hc : ((j:ℝ)+1)*3 ≤ b := by linarith only [h,hb]
  rw [sq]
  exact mul_le_mul hn hc (by positivity) (by linarith only [hb])

lemma table_mod (hm : ∀ s, matchesAt A q (site (I:=I) Z s) (site (I:=I) Z' s))
    (i : Fin I.n) (k : Var j) : (Z i k:ZMod q) = Z' i k := by
  have hs (s) := (hm s).1 i
  simp only [site,face_eq,atFace] at hs
  have h₀ := hs ∅
  simp only [sum_empty,add_zero] at h₀
  cases k with
  | none => exact h₀
  | some r =>
    have hr := hs {r}
    rw [sum_singleton,sum_singleton,Int.cast_add,Int.cast_add,h₀] at hr
    exact add_left_cancel hr

end LiftLaw
end DN
end FourTerm
