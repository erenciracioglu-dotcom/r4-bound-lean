module

public import FourTermBound.DVHybridCost
public import FourTermBound.DVCXBill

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

open MeasureTheory CX
variable {q : ℕ}

open DS

variable {r : ℝ}

lemma Frame.atReal_close (F : Frame p I) {x y : Vec I.n} {s t : Vec 32}
    (hr : 0 ≤ r) (hx : ∀ i, |x i-y i| ≤ r) (hs : ∀ i, |s i-t i| ≤ r) (i : Fin I.n) :
    |F.atReal x s i - F.atReal y t i| ≤ r := by
  have ht : 0 < tau (B p) := exp_pos _
  have ht' : tau (B p) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hb := sum_le_sum (s:=univ) fun j _ => F.tail_le i j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hb
  have h₁ : (32:ℝ)*(2*jitter (tau (B p)) I.n) ≤ tau (B p)/500 := by
    rw [← jitter_total _ I.n]
    exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) I.n])
      (by have := jitter_pos (n:=I.n) ht;positivity)
  rw [Frame.atReal,Frame.atReal,add_sub_add_left_eq_sub,add_sub_add_comm]
  simp only [Matrix.mulVec,dotProduct,← sum_sub_distrib,← mul_sub]
  apply (abs_add_le _ _).trans
  apply (add_le_add (linear_cost (x:=F.A i) (y:=fun j => x j-y j) hx)
    (linear_cost (x:=F.tail i) (y:=fun j => s j-t j) hs)).trans
  rw [← add_mul]
  exact mul_le_of_le_one_left hr (by linarith only [F.narrow.row ht i,hb,h₁,ht'])

lemma Products.out_close (D : Products p a l) {x y : Vec l} (hp : 100 ≤ B p)
    (hr : 0 ≤ r) (h₁ : r ≤ 1) (hy : ∀ i, |y i| ≤ 2) (hx : ∀ i, |x i-y i| ≤ r)
    (i : Fin a) : |D.out x i - D.out y i| ≤ 10*B p*r := by
  have hxx (j) : |x j| ≤ 3 := by linarith only [abs_sub_abs_le_abs_sub (x j) (y j),hx j,hy j,h₁]
  rw [Products.out,Products.out,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ : Fin (realPairs p), 10*r)
  · apply sum_le_sum
    intro j _
    let k := D.row i j
    let t := D.col i j
    rw [show D.coeff i j*x k*x t - D.coeff i j*y k*y t =
      D.coeff i j * ((x k-y k)*x t+y k*(x t-y t)) by ring,abs_mul]
    have he : |D.coeff i j| ≤ 2 := (D.size i j).2.trans
      (mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith only [hp])))
    apply (mul_le_mul he (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul (hx k) (hxx t) (abs_nonneg _) hr,
      mul_le_mul (hy k) (hx t) (abs_nonneg _) (by norm_num)]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (real_pairs_B hp) (by norm_num)) hr

end DN
end FourTerm
