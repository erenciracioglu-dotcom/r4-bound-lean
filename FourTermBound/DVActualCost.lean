module

public import FourTermBound.DVAxisCost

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



open CoeffRow

open DM
attribute [local irreducible] thresholdLarge wideCase

variable {u : Word A.total}

lemma specified_sum (e : Fin n → Fin l) (G : Blocks n a m) (v : Word l) (i : Fin a) :
    ∑ m, v m * extendWord e (specified G i) m =
      v (mon none (some (e (G.r i)))) +
        ∑ k, v (mon (some (e (G.x i k))) (some (e (G.y i k)))) := by
  have hh (s t : Var n) : renamed e (mon s t) = mon (s.map e) (t.map e) := by
    rcases mon_cases s t with h|h <;> rw [renamed,h]
    exact mon_sym _ _
  rw [read_extended]
  simp only [specified,Pi.add_apply,Finset.sum_apply,mul_add,sum_add_distrib,mul_sum]
  rw [sum_comm (f:=fun (k : Mono n) (r : Fin m) =>
    v (renamed e k) * unitAt (mon (some (G.x i r)) (some (G.y i r))) k)]
  simp [unitAt,hh]

lemma block_cost (S : DN.Sheets p w U A.b) (e : Fin S.n → Fin A.total)
    (he : ∀ i, A.sides (e i) = side (B p) S.R S.N i) (hu : Allowed A u) (i : Fin S.a) :
    |((∑ m, u m * extendWord e (specified S.R i) m:ℤ):ℝ)| ≤ S.N i^2 * axisCost p := by
  have h (k : Fin S.n) : sideAt A (some (e k)) ≤ exp (-B p)*DN.unit S.R S.N k := by
    rw [sideAt,he,side]
    exact Nat.floor_le (mul_nonneg (exp_pos _).le
      ((exp_pos _).le.trans (unit_bounds A.big S.size S.R k).1))
  have hr := h (S.R.r i)
  rw [unit_r] at hr
  rw [specified_sum,Int.cast_add,Int.cast_sum]
  apply (abs_add_le _ _).trans
  have hv := hu none (some (e (S.R.r i)))
  rw [sideAt,one_mul] at hv
  apply le_trans (b:=exp (-B p)*S.N i^2 + ∑ _ : Fin (pairs p), (exp (-B p)*S.N i)^2)
  · refine add_le_add (hv.trans hr) ((abs_sum_le_sum_abs _ _).trans ?_)
    refine sum_le_sum fun k _ => ?_
    apply (hu _ _).trans
    have hx := h (S.R.x i k)
    have hy := h (S.R.y i k)
    rw [unit_x] at hx
    rw [unit_y] at hy
    rw [sq]
    exact mul_le_mul hx hy (Nat.cast_nonneg _) (mul_nonneg (exp_pos _).le
      ((exp_pos _).le.trans (S.size i)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (actual_count A.big).2
    (sq_nonneg _)))
  have ht : exp (B p) * exp (-B p) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  calc
    _ = S.N i^2 * ((1+exp (B p)*exp (-B p))*exp (-B p)) := by ring
    _ ≤ _ := by
      rw [ht,axisCost]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by nlinarith only [A.big]) (exp_pos _).le) (sq_nonneg _)

theorem actual_cost (hu : Allowed A u) (i : Axis A) :
    |((∑ m, u m * actualInput A i m:ℤ):ℝ)| ≤ scale A i * axisCost p := by
  cases i with
  | inl i => exact block_cost A.large (firstAt A) A.sides_large hu i
  | inr i => exact block_cost A.small (lastAt A) A.sides_small hu i

end LiftLaw
end DN
end FourTerm
