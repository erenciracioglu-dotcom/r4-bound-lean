module

public import FourTermBound.DVAxisReading
public import FourTermBound.DVSeriesVertices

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

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

namespace LiftLaw
variable (call : Call p C δ w t I f U)

variable {Q : ℕ} {x y : Pt I.n} {h : ℝ} {e : Assign A j q}

def contribution (A : Chart p w U) (s : Face j) (x : Pt I.n) : Vectors A j :=
  fun i k => Series.sign k s * sheetAt A i x

def observed (A : Chart p w U) (X : Table I.n j) : Vectors A j :=
  ∑ s, contribution A s (Cubes.point (rows X) s)

lemma observation (X : Table I.n j) (i : Axis A) :
    observed A X i = Series.extract (fun s => sheetAt A i (Cubes.point (rows X) s)) := by
  funext k
  simp only [observed,Finset.sum_apply,Series.extract,contribution]

lemma contributes (hm : matchesAt A Q x y) (s : Face j) (i : Axis A) (k : Pos j) :
    (Q:ℤ) ∣ contribution A s x i k - contribution A s y i k := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [contribution,sheetAt,Int.cast_sub,Int.cast_mul,Int.cast_sum,hm.2,sub_self]

include call in
lemma contribution_cost (H : DualBounds A b) (hh : 0 ≤ h)
    (hm : ∀ k, |normalizedError A x k-normalizedError A y k| ≤ h) (s : Face j)
    (i : Axis A) (k : Pos j) :
    |(contribution A s x i k:ℝ)-contribution A s y i k| ≤
      scale A i * (4*exp (b^6)*h) := by
  rw [contribution,contribution,Int.cast_mul,Int.cast_mul,← mul_sub,abs_mul]
  apply (mul_le_mul (Series.sign_bound k s) (H.move call hh hm i)
    (abs_nonneg _) (by norm_num)).trans
  exact le_of_eq (by ring)

include call in
theorem observed_range (H : DualBounds A b) (hb : 100 ≤ b) (hj : j ≤ 3)
    {X : Table I.n j} (hc : ∀ s, here A (Cubes.point (rows X) s)) :
    (factors A V e b).Range (b^6) (observed A X) := by
  intro i k
  rw [observation,scale_eq]
  apply (Series.Bundle.word_bound hj (mul_nonneg (scale_nn A i) (exp_pos _).le)
    (fun s => H.cap call (hc s) i) k).trans
  rw [mul_left_comm,mul_comm _ (scale A i)]
  apply mul_le_mul_of_nonneg_left _ (scale_nn _ _)
  apply (mul_le_mul_of_nonneg_right
    (show 32 ≤ exp b by linarith only [hb,add_one_le_exp b]) (exp_pos _).le).trans
  rw [← exp_add,← pow_mul]
  apply exp_monotone
  have hb' : 1 ≤ b := by linarith
  have he : 100*b^6 ≤ b^7 := by rw [show b^7 = b*b^6 by ring]; gcongr
  linarith only [hb,he,le_self_pow₀ hb' (by decide : (6:ℕ) ≠ 0),
    pow_le_pow_right₀ hb' (by decide : 7 ≤ 6*3)]

end LiftLaw
end DN
end FourTerm
