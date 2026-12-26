module

public import FourTermBound.DVCXHull

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
open scoped Pointwise
variable {m a b k : ℕ} {r C : ℝ} {H : Pencil a b m} {A : Hess m}

variable {l : ℕ}

lemma short_rows {ι : Type} [Fintype ι] (h : Fintype.card ι < l)
    (R : ι → Vec m) (c : Fin l → Fin m) :
    ∃ (u : Vec l) (i : Fin l), 0 < |u i| ∧ (∀ j, |u j| ≤ |u i|) ∧
      ∀ z, ∑ j, u j * R z (c j) = 0 := by
  let B : Fin l → ι → ℝ := fun j z => R z (c j)
  have hb : ¬ LinearIndependent ℝ B := by
    intro hi
    have hm := hi.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_fintype_fun_eq_card] at hm
    exact h.not_ge hm
  rw [Fintype.linearIndependent_iff] at hb
  push Not at hb
  obtain ⟨u,hu,j,hj⟩ := hb
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun t => |u t|) ⟨j,mem_univ _⟩
  refine ⟨u,i,(abs_pos.mpr hj).trans_le (hi j (mem_univ _)),fun v => hi v (mem_univ _),?_⟩
  intro z
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,B,Pi.zero_apply] using congrFun hu z

lemma Low.diagonal (h : Low A k r) (hk : k < l)
    (row col : Fin l → Fin m) (hz : ∀ i j, i ≠ j → A (row i) (col j) = 0) :
    ∃ i, |A (row i) (col i)| ≤ l*r := by
  obtain ⟨ι,hi,L,R,hι,hR⟩ := h
  obtain ⟨u,i,hp,hu,he⟩ := short_rows (hι.trans_lt hk) R col
  have h₁ : (∑ j, u j * A (row i) (col j)) = u i * A (row i) (col i) := by
    apply sum_eq_single_of_mem i (mem_univ _)
    intro j _ hj
    rw [hz i j (Ne.symm hj),mul_zero]
  have h₂ : (∑ j, u j * ∑ z, L z (row i)*R z (col j)) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro z _
    simp_rw [mul_left_comm _ (L z (row i)),← mul_sum,he,mul_zero]
  refine ⟨i,le_of_mul_le_mul_left ?_ hp⟩
  rw [← abs_mul,← h₁,← sub_zero (∑ j, u j * A (row i) (col j)),← h₂,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (j : Fin l) :
      |u j*A (row i) (col j)-u j*(∑ z, L z (row i)*R z (col j))| ≤ |u i| * r := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (hu j) (hR _ _) (abs_nonneg _) (abs_nonneg _)
  apply (sum_le_sum fun j _ => hh j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]

end CX
end FourTerm
