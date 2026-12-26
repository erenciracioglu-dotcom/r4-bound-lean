module

public import FourTermBound.DVMeshResidue

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Mesh

variable {n k l : ℕ} {Y A Z : Table n} {L ω x y z : Vec n}
  {i j : Fin n} {s t r b : ℝ} {p q : Pt n}

lemma Family.mix (h : Family A L Y ω) (hL : ∀ j, 0 < L j)
    (hz : Bounded z 1) (hm : ∀ j, z j ≠ 0 → ω j ≤ t) (ht : 0 ≤ t) :
    Scale L (place (Y*A) z) (n*t) := by
  intro l
  rw [place_at]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (j) : |z j*((Y*A) j l:ℝ)| ≤ t*L l := by
    by_cases hj : z j = 0
    · rw [hj,zero_mul,abs_zero]
      exact mul_nonneg ht (hL l).le
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hz j)).trans
      ((h.small j l).trans (mul_le_mul_of_nonneg_right (hm j hj) (hL l).le))
  exact (sum_le_sum (s:=univ) fun j _ => hh j).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc])

lemma Family.replace (h : Family A L Y ω) (hL : ∀ j, 0 < L j)
    (he : place Y z = asReal q) (hz : Bounded z (1/2)) (hi : z i ≠ 0)
    (hm : ∀ j, z j ≠ 0 → ω j ≤ ω i) :
    Family A L (Y.updateRow i q) (Function.update ω i ((n:ℝ)*ω i)) := by
  refine ⟨by rw [vol_replace he]; exact mul_ne_zero hi h.nz,fun j => ?_,fun j => ?_⟩
  · rw [Function.update_apply]
    split
    · exact mul_pos (by exact_mod_cast Fin.pos i) (h.pos _)
    exact h.pos _
  rw [mul_row,Function.update_apply]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl,updateRow_self,← place_int,← he,← place_mul]
    exact h.mix hL (fun a => (hz a).trans (by norm_num)) hm (h.pos _).le
  rw [ite_eq_right hj,show Y.updateRow i q j = Y j by ext l; rw [updateRow_apply,ite_eq_right hj]]
  exact h.small j

def charge (Y : Table n) (ω : Vec n) (k : ℕ) := |vol Y|^k * ∏ j, ω j

lemma charge_replace (h : Family A L Y ω)
    (he : place Y z = asReal q) (hz : Bounded z (1/2)) (i : Fin n)
    (hk : (n:ℝ) ≤ 2^k) :
    charge (Y.updateRow i q) (Function.update ω i ((n:ℝ)*ω i)) k ≤ charge Y ω k := by
  have ha : |z i|^k * n ≤ 1 := by
    apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hz i) k) hk
      (by positivity) (by positivity)).trans
    rw [← mul_pow,show (1/2:ℝ)*2 = 1 by norm_num,one_pow]
  have ht : 0 ≤ ∏ j, ω j := prod_nonneg fun j _ => (h.pos j).le
  rw [charge,vol_replace he,abs_mul,mul_pow,prod_update_of_mem (mem_univ i),
    mul_assoc (n:ℝ),sdiff_singleton_eq_erase,mul_prod_erase _ ω (mem_univ i)]
  unfold charge
  convert mul_le_of_le_one_left (mul_nonneg (pow_nonneg (abs_nonneg (vol Y)) k) ht) ha using 1
  ring

end DG.Mesh
end FourTerm
