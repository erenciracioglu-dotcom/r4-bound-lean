module

public import FourTermBound.DVMeshDet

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

def Short (A : Table n) (L : Vec n) :=
  ∀ p : Pt n, Scale L (asReal (vecMul p A)) 8 → p = 0

lemma Scale.mono (h : Scale L x s) (hL : ∀ i, 0 < L i) (hst : s ≤ t) :
    Scale L x t := fun i => (h i).trans (mul_le_mul_of_nonneg_right hst (hL i).le)

lemma Family.ge (h : Family A L Y ω) (hL : ∀ i, 0 < L i) (hh : Short A L) (i) :
    1 ≤ ω i := by
  by_contra! hc
  apply row_ne h.nz i
  apply hh
  rw [← mul_row]
  exact (h.small i).mono hL (by linarith)

lemma Family.width (h : Family A L Y ω) (hL : ∀ i, 0 < L i) (hh : Short A L)
    (i) : ω i ≤ ∏ j, ω j := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact le_mul_of_one_le_right (h.pos i).le (by
    simpa only [prod_const_one] using prod_le_prod₀ (s:=univ.erase i) (f:=fun _ => (1:ℝ))
      (fun _ _ => zero_le_one) (fun j _ => h.ge hL hh j))

lemma Family.forward (h : Family A L Y ω) (hL : ∀ i, 0 < L i) (hh : Short A L)
    (hz : Bounded z s) (hs : 0 ≤ s) :
    Scale L (place (Y*A) z) ((n:ℝ)*(∏ j, ω j)*s) := by
  intro l
  rw [place_at]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht (i) : |z i*((Y*A) i l:ℝ)| ≤ s*((∏ j, ω j)*L l) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((h.small i).mono hL (h.width hL hh i) l) hs)
  exact (sum_le_sum (s:=univ) fun i _ => ht i).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring)

lemma Family.minor (h : Family A L Y ω) (hL : ∀ i, 0 < L i) (hh : Short A L)
    (hx : Scale L x s) (hs : 0 ≤ s) (i : Fin n) :
    |((real (Y*A)).updateRow i x).det| ≤ (n.factorial:ℝ)*(s*((∏ j, ω j)*(∏ j, L j))) := by
  let w := Function.update ω i (s*ω i)
  have ht (j l) : |(real (Y*A)).updateRow i x j l| ≤ w j * L l := by
    rw [updateRow_apply,show w = Function.update ω i (s*ω i) from rfl,Function.update_apply]
    split
    · exact hx.mono hL (le_mul_of_one_le_right hs (h.ge hL hh i)) l
    exact h.small j l
  apply (product_bound ht).trans_eq
  rw [show w = Function.update ω i (s*ω i) from rfl,prod_update_of_mem (mem_univ i),sdiff_singleton_eq_erase,
    mul_assoc s,mul_prod_erase _ ω (mem_univ i),mul_assoc s]

end DG.Mesh
end FourTerm
