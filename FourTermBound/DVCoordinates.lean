module

public import FourTermBound.DVRecorded

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open DK Matrix

def coord (S : Frame k) (u : Pt k) : Pt k := fun j => (S.M.updateRow j u).det

def solve (S : Frame k) (v : Fin k → Vec a) : Fin k → Vec a :=
  fun j i => (∑ t, (S.M.adjugate j t:ℝ)*v t i) / S.M.det

lemma solve_row (S : Frame k) (v : Fin k → Vec a) (t : Fin k) (i : Fin a) :
    rowValue (S.M t) (fun j => solve S v j i) = v t i := by
  simp only [rowValue,solve,div_eq_mul_inv,mul_sum,sum_mul,← mul_assoc]
  rw [sum_comm]
  have hh (s : Fin k) :
      ∑ j, (S.M t j:ℝ) * S.M.adjugate j s * v s i * (S.M.det:ℝ)⁻¹ =
        if t = s then v s i else 0 := by
    rw [← sum_mul,← sum_mul]
    change rowValue (S.M t) (fun r => S.M.adjugate r s) * _ * _ = _
    rw [adj_column]
    split
    · have hn : (S.M.det:ℝ) ≠ 0 := by exact_mod_cast S.det
      field_simp
    · simp
  simp_rw [hh]
  simp

lemma solve_col (S : Frame k) (v : Fin k → Vec a) (u : Pt k) (i : Fin a) :
    ∑ j, (coord S u j:ℝ)*v j i = (S.M.det:ℝ)*DJ.transpose (solve S v) u i := by
  have he := cramer_row S.M u (fun j => solve S v j i)
  simp_rw [solve_row] at he
  exact he

lemma det_limit (h : Input C b R U F N) {A : Rows k}
    (hh : ∀ i, smallRow (A i) (exp (b^5))) : |(A.det:ℝ)| ≤ exp (b^12) := by
  have hb := h.data.large
  have he : (k:ℝ) ≤ b^5 := h.data.central.trans
    (le_self_pow₀ (by linarith only [hb]) (by decide))
  apply (det_cost (by positivity) he hh).trans
  apply exp_monotone
  have hc : 2 ≤ b^2 := by nlinarith only [hb]
  rw [← pow_mul,show (5:ℕ)*2 = 10 by rfl]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ b^10 by positivity)]

theorem spans (h : Input C b R U F N) (g : Orbit n d k) :
    ∃ P : Pivots a k, Spans R U F g b (b^12) P := by
  obtain ⟨S,hS,hc⟩ := recorded R U F g (b^12) (by linarith only [h.data.large] : 0 ≤ b)
  let row (i : Fin k) := if i ∈ S.free then 0 else S.M i
  have hv (i) : ∃ ν, Observed R U F g b (b^12) (row i) ν := by
    by_cases hi : i ∈ S.free
    · rw [show row i = 0 from ite_eq_left hi]
      exact ⟨0,observed_zero _ _ _ _ _ (by positivity)⟩
    · rw [show row i = S.M i from ite_eq_right hi]
      exact hS.2 i hi
  choose v hh using hv
  refine ⟨⟨row,v,S.M.det,solve S v⟩,S.det,det_limit h hS.1,hh,?_⟩
  intro u ν ho
  refine ⟨coord S u,fun i => ?_,?_,solve_col S v u⟩
  · apply det_limit (A:=S.M.updateRow i u) h
    intro j
    by_cases e : j = i
    · subst j
      simpa only [updateRow_self] using ho.small
    · simpa only [updateRow_ne e] using hS.1 j
  · intro z
    apply Eq.trans _ (cramer_row S.M u z)
    apply sum_congr rfl
    intro j _
    change (coord S u j:ℝ)*rowValue (row j) z = _
    by_cases hj : j ∈ S.free
    · simp only [coord,hc _ _ ho j hj,Int.cast_zero,zero_mul]
    · simp only [coord,row,ite_eq_right hj]

end DJ
end FourTerm
