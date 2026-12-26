module

public import FourTermBound.DVCXPencil

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid CX
namespace DN.Stretch
variable {n m : ℕ} {E L : ℝ}

def go (x y : Vec n) (t : ℝ) : Vec n := fun i => x i + t*(y i-x i)

def Along (f : ℝ → ℝ) : Prop :=
  ∀ r, 2*r^2*(f 1-f 0) = (4*r-2)*(f r-f 0) - (r-1)*(f (2*r)-f 0)

variable {f g : ℝ → ℝ}

lemma Along.add (hf : Along f) (hg : Along g) : Along fun r => f r + g r := by
  intro r
  linarith only [hf r,hg r]

lemma Along.sum (f : Fin n → ℝ → ℝ) (hf : ∀ i, Along (f i)) :
    Along fun r => ∑ i, f i r := by
  intro r
  simp only [← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => hf i r

lemma eval_along (Q : Form n) (x y : Vec n) : Along (fun r => Q.eval (go x y r)) := by
  apply Along.add (f:=fun _ => Q.c) (by intro r;ring)
  refine Along.sum (fun i r => Q.l i * go x y r i +
    (∑ j, Q.H i j * go x y r j) * go x y r i / 2) ?_
  intro i
  apply Along.add (f:=fun r => Q.l i * go x y r i) (by intro r;unfold go;ring)
  simp only [div_eq_mul_inv,sum_mul]
  refine Along.sum (fun j r => Q.H i j * go x y r j * go x y r i * 2⁻¹) ?_
  intro j r
  unfold go
  ring

lemma Along.step (hf : Along f) (hL : 1 ≤ L)
    (h₀ : |f 0| ≤ E) (h₁ : |f L| ≤ E) (h₂ : |f (2*L)| ≤ E) :
    L * |f 1-f 0| ≤ 5*E := by
  have he := (abs_nonneg _).trans h₀
  have h₁' := (abs_sub _ _).trans (add_le_add h₁ h₀)
  have h₂' := (abs_sub _ _).trans (add_le_add h₂ h₀)
  apply le_of_mul_le_mul_left _ (show 0 < 2*L by linarith only [hL])
  calc
    _ = |2*L^2*(f 1-f 0)| := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*L^2)];ring
    _ ≤ (4*L-2)*(E+E) + (L-1)*(E+E) := by
      rw [hf L]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (by linarith only [hL] : 0 ≤ 4*L-2),
        abs_of_nonneg (by linarith only [hL] : 0 ≤ L-1)]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁' (by linarith only [hL]))
        (mul_le_mul_of_nonneg_left h₂' (by linarith only [hL]))
    _ ≤ _ := by linarith only [he]

end DN.Stretch
end FourTerm
