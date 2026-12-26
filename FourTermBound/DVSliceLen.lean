module

public import FourTermBound.DVLoadCap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
variable {n m : ℕ} {x U : ℝ} {V : Progressions n} {j : Fin n}

/-- Only the side, index stride and support consequences of the DT restriction.
A full residue class in a slice of M inputs uses the indices r, r+q, ... below M. -/
structure Subaxis (x : ℝ) (V : Progressions n) (j : Fin n) (U : ℝ) : Prop where
  support : ∀ u ∈ V.support, 0 ≤ u j ∧ (u j:ℝ) < ⌊exp (-x)*U⌋₊
  indexList : ∃ (M q : ℕ) (r : ℤ),
    (⌊exp (-x)*U⌋₊:ℝ) * exp (-x) ≤ M ∧ (q:ℝ) ≤ exp (x^250) ∧
    0 ≤ r ∧ r < q ∧ r < M ∧ V.len j = Stride.len M q r

lemma Subaxis.length (h : Subaxis x V j U) (hx : 100 ≤ x) (hU : exp (5*x) ≤ U) :
    U * exp (-(x^252)) ≤ V.len j := by
  obtain ⟨M,q,r,hM,hq,hr,hr',_,hlen⟩ := h.indexList
  have he : M ≤ 2*q*V.len j := by
    by_cases hm : q ≤ M
    · rw [hlen]
      exact (Stride.len_bounds hr hr' hm).1
    · have hp := Nat.mul_le_mul_left (2*q) (V.nonempty j)
      omega
  have he' : (M:ℝ) ≤ 2*exp (x^250)*V.len j :=
    le_trans (by exact_mod_cast he : (M:ℝ) ≤ 2*q*(V.len j:ℝ)) (by gcongr)
  have hu : 0 < U := (exp_pos _).trans_le hU
  have hf : exp (-x)*U ≤ 2*(⌊exp (-x)*U⌋₊:ℝ) := by
    have ht := mul_le_mul_of_nonneg_left hU (exp_pos (-x)).le
    rw [← exp_add] at ht
    linarith only [ht,add_one_le_exp (-x+5*x),Nat.lt_floor_add_one (exp (-x)*U),hx]
  have hh : U * exp (-x+-x) ≤ 4 * exp (x^250) * V.len j := by
    rw [exp_add]
    linarith only [mul_le_mul_of_nonneg_right hf (exp_pos (-x)).le,hM,he']
  have hs : 4 * exp (x^250) * exp (-(x^252)) ≤ exp (-x+-x) := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 4 ≤ exp 3 by linarith only [add_one_le_exp 3]) (exp_pos _).le) (exp_pos _).le)
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [power_step hx (by decide : 250 < 252),hx,
      le_self_pow₀ (by linarith only [hx] : 1 ≤ x) (by decide : (250:ℕ) ≠ 0)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*exp (x^250))
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hs hu.le).trans hh

lemma Progressions.axis_exists (V : Progressions n) (j : Fin n) (k : ℕ) (hk : k < V.len j) :
    ∃ u ∈ V.support, u j = V.base j + V.step*(k:ℤ) := by
  let u : Pt n := fun i => V.base i + V.step*(if i = j then (k:ℤ) else 0)
  refine ⟨u,(V.mem_support _).mpr ?_,by simp [u]⟩
  intro i
  refine mem_image.mpr ⟨_,mem_Ico.mpr ⟨?_,?_⟩,rfl⟩
  · split <;> omega
  · have h := V.nonempty i
    split <;> subst_vars <;> omega

lemma Subaxis.bounds (h : Subaxis x V j U) (hx : 100 ≤ x) (hu : 0 ≤ U) :
    (V.len j:ℝ) ≤ U ∧ ∀ u ∈ V.support, |(u j:ℝ)| ≤ U := by
  have hh : ∀ u ∈ V.support, (u j:ℝ) < U := by
    intro u hu'
    apply (h.support u hu').2.trans_le
    apply (Nat.floor_le (by positivity)).trans
    exact mul_le_of_le_one_left hu (exp_le_one_iff.mpr (by linarith only [hx]))
  refine ⟨?_,fun u h' => by rw [abs_of_nonneg (by exact_mod_cast (h.support u h').1)]; exact (hh u h').le⟩
  have ht := V.nonempty j
  obtain ⟨u,hu',he⟩ := V.axis_exists j (V.len j - 1) (by omega)
  obtain ⟨v,hv,hv'⟩ := V.axis_exists j 0 ht
  have hv₀ := (h.support v hv).1
  simp only [hv',Nat.cast_zero,mul_zero,add_zero] at hv₀
  have hs := Nat.le_mul_of_pos_left (V.len j - 1) V.positive
  have hs' : (V.len j:ℤ) ≤ u j + 1 := by rw [he,← Nat.cast_mul]; omega
  have hf := (h.support u hu').2
  have hf' : u j < (⌊exp (-x)*U⌋₊:ℤ) := by exact_mod_cast hf
  apply le_trans _ ((Nat.floor_le (by positivity : 0 ≤ exp (-x)*U)).trans
    (mul_le_of_le_one_left hu (exp_le_one_iff.mpr (by linarith only [hx]))))
  exact_mod_cast (by omega : V.len j ≤ ⌊exp (-x)*U⌋₊)

end FourTerm
