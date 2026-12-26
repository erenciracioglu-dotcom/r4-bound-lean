module

public import FourTermBound.DVDGGlobal
public import FourTermBound.DVDGCubePrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m d k D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {P : DI.Sample.Path n J.n} {w : Pt n → ℝ} {F : Test d k}
  {a : Pt J.n → ℂ} {R : Rule (DI.Sample.Path n J.n)}


variable {W H : Padded I → ℝ} {Q : QuadSeries I.n}
attribute [local irreducible] npowRec

def iterations (b : ℝ) := ⌈exp (3*b^280)⌉₊

lemma enough_steps (hb : 100 ≤ b) : 1 < (iterations b:ℝ) * exp (-(b^280))^2 := by
  have hp : 0 < b^280 := by positivity
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (exp (3*b^280)))
    (sq_nonneg _))
  rw [sq,← exp_add,← exp_add,one_lt_exp_iff]
  linarith only [hp]

lemma steps_bound (hb : 100 ≤ b) : (iterations b:ℝ) ≤ exp (4*b^280) := by
  have hp : b ≤ b^280 := le_self_pow₀ (by linarith only [hb]) (by decide)
  apply (Nat.ceil_lt_add_one (exp_pos (3*b^280)).le).le.trans
  rw [show 4*b^280 = 3*b^280 + b^280 by ring,exp_add]
  linarith only [one_le_exp (show 0 ≤ 3*b^280 by positivity),mul_le_mul_of_nonneg_left
    (show 2 ≤ exp (b^280) by linarith only [hb,hp,add_one_le_exp (b^280)])
      (exp_pos (3*b^280)).le]

def trained (Y : Finset (Term n)) (w : Term n → ℝ) : QuadSeries n :=
  ⟨Y,fun i => w i⟩

lemma trained_small {Y : Finset (Term n)} {w : Term n → ℝ} (hb : 100 ≤ b)
    (hy : Y.card ≤ iterations b)
    (hw : ∀ i ∈ Y, Data i.F (b^280) ∧ |w i| ≤ (iterations b:ℝ)) :
    (trained Y w).Small (b^289) := by
  have hp : 1 ≤ b := by linarith only [hb]
  have he : (Y.card:ℝ) ≤ exp (4*b^280) := (Nat.cast_le.mpr hy).trans (steps_bound hb)
  have hc := Cubes.gap hb (by decide : 280 < 289)
  have ht : 0 ≤ b^280 := by positivity
  refine ⟨he.trans (exp_monotone (by linarith only [ht,hc])),?_,fun i hi =>
    (hw i hi).1.increase (pow_le_pow_right₀ hp (by decide))⟩
  change ∑ i ∈ Y, ‖(w i:ℂ)‖ ≤ _
  apply (sum_le_sum (s:=Y) (g:=fun _ => exp (4*b^280)) fun i hi => ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [ht,hc]
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (hw i hi).2.trans (steps_bound hb)

end DG
end FourTerm
