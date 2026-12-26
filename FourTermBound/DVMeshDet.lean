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

/- Same determinant estimate as DD.Volume, stated here with the smaller import list. -/
lemma term_bound {A : Matrix (Fin n) (Fin n) ℝ} {u v : Vec n}
    (h : ∀ i j, |A i j| ≤ u i * v j) (σ : Equiv.Perm (Fin n)) :
    |((↑(Equiv.Perm.sign σ):ℤ):ℝ) * ∏ i, A (σ i) i| ≤
      (∏ i, u i)*(∏ j, v j) := by
  have he : |((↑(Equiv.Perm.sign σ):ℤ):ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
  rw [abs_mul,he,one_mul,abs_prod]
  apply (prod_le_prod₀ (s:=univ) (fun i _ => abs_nonneg (A (σ i) i))
    (fun i _ => h (σ i) i)).trans
  rw [prod_mul_distrib,Equiv.prod_comp]

lemma product_bound {A : Matrix (Fin n) (Fin n) ℝ} {u v : Vec n}
    (h : ∀ i j, |A i j| ≤ u i * v j) :
    |A.det| ≤ (n.factorial:ℝ)*((∏ i, u i)*(∏ j, v j)) := by
  rw [det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using
    sum_le_sum (s:=univ) (fun σ _ => term_bound h σ)

def initial (n : ℕ) := (n.factorial:ℝ)*4^n
def price (n k : ℕ) := (initial n)^k*4^n

lemma Family.initial_det (h : Family A L Y ω) (ha : vol A ≠ 0)
    (hh : (∏ i, ω i)*(∏ j, L j) ≤ 4^n*|vol A|) :
    |vol Y| ≤ initial n := by
  apply le_of_mul_le_mul_right _ (abs_pos.mpr ha)
  rw [← abs_mul,← vol_mul,initial,mul_assoc]
  exact (product_bound (A:=real (Y*A)) (u:=ω) (v:=L)
    (fun i j => h.small i j)).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))

lemma Family.price_bound (h : Family A L Y ω) (hL : ∀ j, 0 < L j)
    (ha : vol A ≠ 0) (hh : (∏ i, ω i)*(∏ j, L j) ≤ 4^n*|vol A|) (k : ℕ) :
    |vol Y|^k * (∏ j, ω j) * (∏ j, L j) ≤ price n k*|vol A| := by
  have hw : 0 ≤ ∏ j, ω j := prod_nonneg fun j _ => (h.pos j).le
  have hl : 0 ≤ ∏ j, L j := prod_nonneg fun j _ => (hL j).le
  rw [price,mul_assoc,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h.initial_det ha hh) k) hh
    (mul_nonneg hw hl) (pow_nonneg ((abs_nonneg _).trans (h.initial_det ha hh)) k)

end DG.Mesh
end FourTerm
