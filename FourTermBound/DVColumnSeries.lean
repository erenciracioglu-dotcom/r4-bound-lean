module

public import FourTermBound.DVColumnChance
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}
variable {D N : ℕ}

def excess (D : ℕ) (X : Table 32 j) :=
  Full (rows X) ∧ D^9 < (imageGroup X).index

def occurs (j m : ℕ) (X : Table 32 j) := ∃ c : Code j m, represented c X

lemma locate {X : Table 32 j} (hj : j ≤ 3) (hL : 0 < L) (hD : 0 < D)
    (hx : X ∈ mats 32 j L) (h : excess D X) :
    ∃ m ∈ Ico D (6*L^3+1), occurs j m X := by
  have hj' : 0 < j := by
    by_contra! he
    have hp : Periods (imageGroup X) 1 := fun i => False.elim (by have := i.isLt; omega)
    exact h.2.not_ge (hp.index.2.trans (by rw [one_pow]; exact Nat.one_le_pow _ _ hD))
  obtain ⟨p,hp⟩ := Cube.exists_pivot (u:=rows X) h.1
  obtain ⟨m,hm,hb,hc,hi⟩ := largest (diff_covers (X:=rows X) p) (Int.natAbs_pos.mpr hp) hj'
  have hh : D ≤ m := by
    by_contra! he
    have ht := (Nat.pow_le_pow_right hm
      (show j*j ≤ 9 from (Nat.mul_le_mul hj hj))).trans (Nat.pow_le_pow_left he.le 9)
    exact h.2.not_ge (hc.index.2.trans ht)
  obtain ⟨c,hr⟩ := hc.code
  exact ⟨m,mem_Ico.mpr ⟨hh,Nat.lt_succ_of_le (hb.trans (det_size hj hL hx p))⟩,c,hr,hi⟩

lemma series_term (hj : j ≤ 3) (hm : 0 < m) (hL : 0 < L) (hu : m ≤ 6*L^3) :
    freq (mats 32 j L) (occurs j m) ≤
      (2^7*48^10) * (1/(m:ℝ) - 1/((m+1:ℕ):ℝ)) := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  apply (freq.union (u:=univ) represented
    (fun X _ h => by obtain ⟨c,hc⟩ := h; exact ⟨c,mem_univ _,hc⟩)).trans
  apply (sum_le_sum fun c _ => represented_bound c hm hL hu).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Nat.cast_add,Nat.cast_one]
  have hc : (Fintype.card (Code j m):ℝ) ≤ (2*(m:ℝ))^6 := by
    apply (Nat.cast_le.mpr (code_bound hj m)).trans
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hp]) 6
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  have hm' : 0 < (m:ℝ) := by linarith only [hp]
  field_simp
  nlinarith only [hp,le_self_pow₀ hp (by decide : (3:ℕ) ≠ 0)]

lemma series_sum (_hD : 0 < D) (N : ℕ) :
    ∑ m ∈ Ico D N, (1/(m:ℝ) - 1/((m+1:ℕ):ℝ)) ≤ 1/(D:ℝ) := by
  by_cases h : D ≤ N
  · have he := sum_Ico_sub (fun m => 1/(m:ℝ)) h
    rw [sum_sub_distrib] at he ⊢
    linarith only [he,show 0 ≤ 1/(N:ℝ) by positivity]
  rw [Ico_eq_empty_of_le (le_of_not_ge h),sum_empty]
  positivity

theorem excess_bound (hj : j ≤ 3) (hL : 0 < L) (hD : 0 < D) :
    freq (mats 32 j L) (excess D) ≤ (2^7*48^10)/(D:ℝ) := by
  apply (freq.union (occurs j) (fun _ hx => locate hj hL hD hx)).trans
  apply (sum_le_sum (fun m hm => series_term hj (hD.trans_le (mem_Ico.mp hm).1) hL
    (Nat.le_of_lt_succ (mem_Ico.mp hm).2))).trans
  rw [← mul_sum,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (series_sum hD _) (by positivity)

end Count
end Cubes
end FourTerm
