module

public import FourTermBound.DVFreeSlots
public import FourTermBound.DVRedrawAtom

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

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole

open CoeffRow
attribute [local irreducible] thresholdLarge wideCase
variable (hD : D.Clear) (i : Fin A.a) (a₀ : Fin (rank p)) (b₀ : Fin (width p))

open Function
lemma extend_update {e : Fin l → Fin n} (he : Function.Injective e)
    (z : Word l) (m : Mono l) (x : ℤ) :
    extendWord e (update z m x) = update (extendWord e z) (renamed e m) x := by
  funext k
  by_cases hk : k = renamed e m
  · subst k
    rw [extend_read he,update_self,update_self]
  rw [update_of_ne hk]
  simp only [extendWord,Finset.sum_apply,Pi.smul_apply]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b = m
  · subst b
    simp [DM.unitAt,hk]
  rw [update_of_ne hb]

include call

lemma depth_large (hs : (T p:ℝ)^1000 ≤ Y) : (T p:ℝ)^900 ≤ depth p Y := by
  have ht := Sheet.time_lower call
  have hu : 1 ≤ (T p:ℝ) := by linarith only [ht]
  have hz : 1/(T p:ℝ) ≤ sigma p := by
    rw [← time_eq,one_div,← exp_neg,sigma,exp_le_exp]
    exact neg_le_neg (base_time call)
  rw [depth,le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul hz hs (by positivity) (exp_pos _).le)
  rw [← pow_add,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_succ]
  exact pow_le_pow_right₀ hu (by decide)

lemma depth_pos (hs : (T p:ℝ)^1000 ≤ Y) : 0 < depth p Y := by
  have ht := time_pos p
  exact (pow_pos ht _).trans_le (depth_large call hs)

include hD

lemma redraw_free (hs : (T p:ℝ)^1000 ≤ Y) (g : Word A.total → ℝ) :
    ∑ z ∈ bigPool (A:=A) D i Y, bigWeight (A:=A) D i Y z * g z =
    ∑ z ∈ bigPool (A:=A) D i Y, bigWeight (A:=A) D i Y z *
      (Bump.law (depth_pos call hs)).apply (fun x => g (update z (crossPair call A a₀ b₀) x)) := by
  by_cases hy : wideCase p Y
  · simp only [bigPool,bigWeight,hy,ite_true]
    exact (allRow (A:=A) D i).redraw A.big (base_time call) (enough_wide i hy.le)
      (depth_pos call hs) (cross_plain call hD i a₀ b₀) (cross_depth call hD i a₀ b₀ Y) _
  rw [short_sum D i Y hy,short_sum D i Y hy]
  have he := (pureRow (A:=A) D i).redraw A.big (base_time call) (pure_wide i hs)
    (depth_pos call hs) (small_plain call hD i a₀ b₀) (small_depth call hD i a₀ b₀ Y)
    (fun u => g (extendWord (keepLong A) u))
  simp_rw [extend_update (keep_inj A),cross_rename] at he
  exact he

end LiftLaw
end DN
end FourTerm
