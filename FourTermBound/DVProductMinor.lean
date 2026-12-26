module

public import FourTermBound.DVProductMatrix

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
variable {F : Table n j → ℤ} {u : Fin n → Var j} {ε : ℝ}
open Matrix
variable {e : Moving j × Bool → Fin n}

lemma moving_card (hj : j ≤ 3) : Fintype.card (Moving j × Bool) ≤ 12 := by
  interval_cases j <;> decide

def scaled (e : Moving j × Bool → Fin n) (X : Table n j) (L : ℕ) :=
  (Int.castRingHom ℝ).mapMatrix (squareMatrix e X) *
    Matrix.diagonal (fun i => if i = root j then (1:ℝ) else ((L:ℝ)^2)⁻¹)

lemma scaled_apply (X : Table n j) (L : ℕ) (r c : Pos j) :
    scaled e X L r c = (squareMatrix e X r c:ℝ) *
      (if c = root j then 1 else ((L:ℝ)^2)⁻¹) := by
  rw [scaled,Matrix.mul_diagonal]
  rfl

lemma scaling (hj : j ≤ 3) (L : ℕ) :
    (∏ i : Pos j, if i = root j then (1:ℝ) else ((L:ℝ)^2)⁻¹) =
      ((L:ℝ)^(Fintype.card (Moving j × Bool)))⁻¹ := by
  have hh : ∏ i : Pos j, (if i = root j then (1:ℝ) else ((L:ℝ)^2)⁻¹) =
      ((((L:ℝ)^2)⁻¹)^(Fintype.card (Pos j)-1)) := by
    rw [← mul_prod_erase univ _ (mem_univ (root j)),ite_eq_left rfl,one_mul]
    have ht : ∏ i ∈ univ.erase (root j), (if i = root j then (1:ℝ) else ((L:ℝ)^2)⁻¹) =
        ∏ _i ∈ univ.erase (root j), ((L:ℝ)^2)⁻¹ :=
      prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
    rw [ht,prod_const,card_erase_of_mem (mem_univ _),card_univ]
  rw [hh,inv_pow,← pow_mul,pos_card hj,moving_size hj,show 1+j+j.choose 2-1 = j+j.choose 2 by omega]

lemma scaled_det (hj : j ≤ 3) (X : Table n j) (L : ℕ) :
    (scaled e X L).det = (productDet e X:ℝ)/((L:ℝ)^(Fintype.card (Moving j × Bool))) := by
  rw [scaled,det_mul,Matrix.det_diagonal,scaling hj,← RingHom.map_det,div_eq_mul_inv]
  rfl

variable {I : Box} {V : Progressions I.n}

theorem product_small (h : DI.Slice b I V) (hb : 100 ≤ b) (hj : j ≤ 3)
    (hL : exp (b^3) ≤ L) {d : Moving j × Bool → Fin I.n} (hi : Function.Injective d)
    (he : ∀ k, I.H (d k) = L) :
    freq (cubes j V) (fun X => |(scaled d X L).det| < exp (-(b^4))) ≤ exp (-1000*b) := by
  let f := Fintype.equivFin (Moving j × Bool)
  let r := d ∘ f.symm
  have hv := slice_long h (e:=r) (fun k => he (f.symm k))
  have hs := (sample V (hi.comp f.symm.injective) (weak b L (productDet f))).trans_le
    ((product_slope f).slice (product_test f) hv hb hL hj (moving_card hj))
  apply le_trans _ hs
  apply freq.mono
  intro X _ hx
  have hp : 0 < (L:ℝ) := (exp_pos _).trans_le hL
  rw [scaled_det hj,abs_div,abs_of_pos (pow_pos hp _),div_lt_iff₀ (by positivity)] at hx
  have hm : squareMatrix f (X ∘ (d ∘ f.symm)) = squareMatrix d X := by
    ext i c
    rcases pos_cases c with rfl|⟨t,rfl⟩
    · rfl
    rw [square_moving,square_moving]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rw [weak,productDet,hm]
  exact hx

end Count
end Cubes
end FourTerm
