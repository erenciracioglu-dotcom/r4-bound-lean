module

public import FourTermBound.DVKernelCost
public import FourTermBound.DVFejerSeries

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Fejer
open Grid Fourier Integral DJ
open scoped ComplexConjugate
variable {k d : ℕ} {F : Test d k} {b r : ℝ}

theorem uniform {M : ℕ} (hp : 0 < M) (h : Data F b) (hr : 0 < r) (x : Vec d) (z : Vec k) :
    ‖(F.F x z:ℂ) - series (points M k) F x z‖ ≤ exp b*r + 1/r^2*(k/M) := by
  let s := points M k
  have hs : s.Nonempty := present hp k
  have hi : (s.card:ℝ) > 0 := by exact_mod_cast card_pos.mpr hs
  have h₁ := (bounded s).mul (finite.const (F.F x z:ℂ))
  have h₂ := smooth_bound s F x z
  have hh := (Integral.dom (h₁.sub h₂) (bound_finite (cube k hp) b r)
    (majorant (I:=cube k hp) h hr x z)).trans (bound_avg hp k b r)
  rw [Integral.sub h₁ h₂,Integral.mul_right _ (bounded s),mass,smooth_eq hs,
    ← mul_sub,norm_mul,Complex.norm_natCast] at hh
  apply le_of_mul_le_mul_left _ hi
  rw [mul_comm (s.card:ℝ) (exp b*r+_)]
  exact hh

lemma rows_bound {M : ℕ} {u : Pt k} (hu : u ∈ rows (points M k)) :
    smallRow u (M:ℝ) := by
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  intro a
  have h₁ := mem_Ico.mp (Fintype.mem_piFinset.mp hi a)
  have h₂ := mem_Ico.mp (Fintype.mem_piFinset.mp hj a)
  change 0 ≤ i a ∧ i a < M at h₁
  change 0 ≤ j a ∧ j a < M at h₂
  change |((i a - j a:ℤ):ℝ)| ≤ _
  exact_mod_cast (show |i a-j a| ≤ (M:ℤ) by rw [abs_le]; omega)

lemma rows_count {M : ℕ} (hb : 100 ≤ b) (hk : (k:ℝ) ≤ b) (hM : (M:ℝ) ≤ exp (10*b^4)) :
    ((rows (points M k)).card:ℝ) ≤ exp (b^6) := by
  apply le_trans (Nat.cast_le.mpr (show (rows (points M k)).card ≤
    ((points M k) ×ˢ (points M k)).card from card_image_le))
  rw [card_product,Fourier.size,Nat.cast_mul,Nat.cast_pow]
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hM k
  apply (mul_self_le_mul_self (by positivity) h).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ b^4 by positivity),
    power_step hb (by decide : 5 < 6),pow_nonneg (show 0 ≤ b by linarith) 5]

lemma scales {M : ℕ} (hb : 100 ≤ b) (hk : (k:ℝ) ≤ b) (hM : exp (9*b^4) ≤ M) :
    exp b*exp (-(2*b^4)) + 1/(exp (-(2*b^4)))^2*(k/M) ≤ exp (-(b^4)) := by
  have hx := le_self_pow₀ (by linarith only [hb] : 1 ≤ b) (by decide : (4:ℕ) ≠ 0)
  have hs : exp b*exp (-(2*b^4)) ≤ exp (-(b^4))/2 := by
    rw [← exp_add,le_div_iff₀ (by norm_num)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [power_step hb (by decide : 1 < 4),hb]
  have ht : 1/(exp (-(2*b^4)))^2*(k/M) ≤ exp (-(b^4))/2 := by
    have hk' : (k:ℝ) ≤ exp b := by linarith only [hk,add_one_le_exp b]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show (k:ℝ)/M ≤ exp b/exp (9*b^4) by gcongr) (by positivity : 0 ≤ 1/(exp (-(2*b^4)))^2))
    rw [sq,← exp_add,one_div,← exp_neg,← exp_sub,← exp_add,le_div_iff₀ (by norm_num)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [hx,hb]
  linarith only [hs,ht]

theorem vertical {C : ℕ} (hc : 100 ≤ C) : Vertical C := by
  intro d k F b ht h
  have hb : 100 ≤ b := le_trans (by exact_mod_cast hc : (100:ℝ) ≤ C) ht
  let M := ⌈exp (9*b^4)⌉₊
  have h₀ : exp (9*b^4) ≤ M := Nat.le_ceil _
  have hp : 0 < M := Nat.cast_pos (α:=ℝ) |>.mp ((exp_pos _).trans_le h₀)
  have h₁ : (M:ℝ) ≤ exp (10*b^4) := by
    apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    have hx := le_self_pow₀ (by linarith only [hb] : 1 ≤ b) (by decide : (4:ℕ) ≠ 0)
    rw [show 10*b^4 = 9*b^4+b^4 by ring,exp_add]
    linarith only [one_le_exp (show 0 ≤ 9*b^4 by positivity),
      mul_le_mul_of_nonneg_left (show 2 ≤ exp (b^4) by linarith only [add_one_le_exp (b^4),hx,hb])
        (exp_pos (9*b^4)).le]
  have h₂ := h₁.trans (exp_monotone (show 10*b^4 ≤ b^5 by
    linarith only [power_step hb (by decide : 4 < 5),show 0 ≤ b^4 by positivity]))
  refine ⟨⟨rows (points M k),fun u x => (weight (points M k) u:ℂ)*coef F u x,
    fun u hu => weighted h (fun i => (rows_bound hu i).trans h₂)
      (by unfold weight; positivity) (weight_le _ _), rows_count hb h.central h₁,?_⟩⟩
  intro x z
  exact (uniform hp h (exp_pos _) x z).trans (scales hb h.central h₀)

end Fejer
end FourTerm
