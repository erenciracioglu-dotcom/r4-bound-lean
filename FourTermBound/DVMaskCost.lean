module

public import FourTermBound.DVOutputs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing Local
attribute [local irreducible] B T P
namespace DT
variable {x : ℝ} {a d o p m k : ℕ} {w : ℝ} {I : Box} {U : Fiber I d}

lemma cap_mul {x y : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (h' : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ x*y ∧ x*y ≤ 1 :=
  ⟨mul_nonneg h.1 h'.1,(mul_le_of_le_one_right h.1 h'.2).trans h.2⟩

lemma mask_cost (hx : 100 ≤ x) (hd : (d:ℝ) ≤ x) (ha : (a:ℝ) ≤ x) (ho : (o:ℝ) ≤ x) :
    (d:ℝ)*4 + a*(exp (x^10)/radius x) + o*(exp (10*x)*exp (x^10)) ≤ dtLip x := by
  have hx' : 1 ≤ x := by linarith only [hx]
  have h₁ : x ≤ exp x := by linarith only [add_one_le_exp x]
  have h₂ := le_self_pow₀ hx' (by decide : (10:ℕ) ≠ 0)
  have h₃ := pow_le_pow_right₀ hx' (by decide : 10 ≤ 80)
  have h₄ := power_step hx (by decide : 80 < 81)
  have h₅ := power_step hx (by decide : 81 < 250)
  have H : (d:ℝ)*4 ≤ exp (x^81) := by
    apply (mul_le_mul (hd.trans h₁) (show 4 ≤ exp x by linarith only [hx,h₁]) (by norm_num)
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hx,h₂,h₃,h₄]
  have H' : (a:ℝ)*(exp (x^10)/radius x) ≤ exp (x^81) := by
    unfold radius
    apply (mul_le_mul_of_nonneg_right (ha.trans h₁) (by positivity)).trans
    rw [← exp_sub,← exp_add,exp_le_exp]
    linarith only [hx,h₂,h₃,h₄]
  have H'' : (o:ℝ)*(exp (10*x)*exp (x^10)) ≤ exp (x^81) := by
    apply (mul_le_mul_of_nonneg_right (ho.trans h₁) (by positivity)).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hx,h₂,h₃,h₄]
  apply (add_le_add (add_le_add H H') H'').trans
  rw [show exp (x^81)+exp (x^81)+exp (x^81) = 3*exp (x^81) by ring]
  apply (mul_le_mul_of_nonneg_right (show 3 ≤ exp 2 by linarith only [add_one_le_exp 2])
    (exp_pos _).le).trans
  rw [← exp_add,dtLip,exp_le_exp]
  linarith only [h₅,one_le_pow₀ hx' (n:=81)]

structure Ramp (j : ℕ) (x : ℝ) where
  val : Vec j → ℝ
  cap : ∀ y, 0 ≤ val y ∧ val y ≤ 1
  lip : Lip val (exp (x^32))

namespace Outputs
variable {S : Setup p w U m k} (O : Outputs S) (R : Ramp I.n (B p)) (z : Vec O.a)

def mask (y : Vec I.n) (b : Vec d) :=
  R.val y * cutoff b * O.tentWeight z b * O.omitWeight b

theorem mask_bounds (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) :
    MaskBounds (O.mask R z) (dtLip (B p)) := by
  have hf (y : Vec I.n) (b : Vec d) := cap_mul (R.cap y) (cutoff_cap b)
  have ht (y : Vec I.n) (b : Vec d) := cap_mul (hf y b) (O.tent_cap z b)
  refine ⟨fun y b => cap_mul (ht y b) (O.omit_cap b),?_,?_,?_⟩
  · intro y b h
    exact cutoff_stop (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
  · intro b
    apply (((R.lip.factor _ (cutoff_cap b)).factor _ (O.tent_cap z b)).factor _
      (O.omit_cap b)).increase
    exact exp_monotone (pow_le_pow_right₀ (by linarith only [hx]) (by decide : 32 ≤ 250))
  · intro y
    have h : Lip (fun b : Vec d => R.val y * cutoff b) (d*4) := by
      simpa only [mul_comm _ (R.val y)] using (cutoff_lip (d:=d)).factor _ (R.cap y)
    have he := O.dims
    apply ((h.mul (O.tent_lip z) (hf y) (O.tent_cap z)).mul O.omit_lip (ht y) O.omit_cap).increase
    exact mask_cost hx hd ((Nat.cast_le.mpr (by omega : O.a ≤ d)).trans hd)
      ((Nat.cast_le.mpr (by omega : O.o ≤ d)).trans hd)

end Outputs
end DT
end FourTerm
