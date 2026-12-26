module

public import FourTermBound.DVProjection

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
variable {B k : ℝ} {m n d : ℕ} {q : ℤ} {I : Box}

def stepWidth (k : ℝ) := exp (-(k^3))
def margin (k : ℝ) (d : ℕ) := ((d:ℝ)+1)*exp (-k)

lemma margin_pos (k : ℝ) (d : ℕ) : 0 < margin k d := by
  unfold margin
  positivity

lemma step_small (hk : 100 ≤ k) : stepWidth k ≤ 1/10 := by
  rw [stepWidth,exp_neg,one_div]
  apply inv_anti₀ (by norm_num)
  linarith only [add_one_le_exp (k^3),hk,
    le_self_pow₀ (by linarith only [hk] : 1 ≤ k) (by decide : (3:ℕ) ≠ 0)]

lemma step_margin (hk : 100 ≤ k) (hn : (n:ℝ) ≤ k) (d : ℕ) :
    margin k d + 2*stepWidth k*n ≤ margin k (d+1) := by
  have hn' : (n:ℝ) ≤ exp k := by linarith only [hn,add_one_le_exp k]
  have he : 2*stepWidth k*n ≤ exp (-k) := by
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (show 0 ≤ stepWidth k from (exp_pos _).le))
      hn' (Nat.cast_nonneg _) (by unfold stepWidth; positivity))
    rw [stepWidth,← exp_add,← exp_add,exp_le_exp]
    have hs := power_step hk (by decide : 1 < 3)
    rw [pow_one] at hs
    linarith only [hk,hs]
  rw [margin,margin,Nat.cast_succ]
  linarith only [he]

lemma step_error (hk : 100 ≤ k) (hn : (n:ℝ) ≤ k) :
    exp (2*k^2)*phError n (exp k) (stepWidth k) ≤ exp (-k) := by
  have h₁ : (n:ℝ) ≤ exp k := by linarith only [hn,add_one_le_exp k]
  have h₂ : 1 + 4*(n:ℝ)^2*exp k ≤ exp (4*k) := by
    have h₃ : (n:ℝ)^2*exp k ≤ exp (3*k) := by
      apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2)
        (exp_pos _).le)
      rw [sq,← exp_add,← exp_add]
      exact exp_monotone (by linarith only)
    have h₄ := one_le_exp_iff.mpr (show 0 ≤ 3*k by linarith only [hk])
    have h₅ : 5 ≤ exp k := by linarith only [add_one_le_exp k,hk]
    rw [show 4*k = k+3*k by ring,exp_add]
    linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₅ (exp_pos (3*k)).le]
  have ht : phError n (exp k) (stepWidth k) =
      (1+4*(n:ℝ)^2*exp k)*stepWidth k := by unfold phError; ring
  rw [ht]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ stepWidth k from (exp_pos _).le)) (exp_pos _).le)
  rw [stepWidth,← exp_add,← exp_add,exp_le_exp]
  linarith only [hk,power_step hk (by decide : 2 < 3),
    le_self_pow₀ (by linarith only [hk] : 1 ≤ k) (by decide : (2:ℕ) ≠ 0)]

lemma prep_stride (hk : 100 ≤ k) (hm : 0 < m) (hq : q ≠ 0)
    (hm' : (m:ℝ) ≤ exp k) (hq' : |(q:ℝ)| ≤ exp (2*k^2)) :
    log (2*((m*q.natAbs:ℕ):ℝ)) ≤ k^3 := by
  have hh : 0 < q.natAbs := Int.natAbs_pos.mpr hq
  have he : (q.natAbs:ℝ) ≤ exp (2*k^2) := by rwa [Nat.cast_natAbs,Int.cast_abs]
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  linarith only [(log_le_iff_le_exp (by positivity)).mpr hm',
    (log_le_iff_le_exp (by positivity)).mpr he,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    hk,power_step hk (by decide : 2 < 3),
    le_self_pow₀ (by linarith only [hk] : 1 ≤ k) (by decide : (2:ℕ) ≠ 0)]

lemma prep_side (hk : 100 ≤ k) (hi : I.Long (k^10)) (hm : 0 < m)
    (hl : log (2*(m:ℝ)) ≤ k^3) (i : Fin I.n) : m ≤ I.H i := by
  have h₁ : log m ≤ log (2*(m:ℝ)) :=
    log_le_log (by positivity) (by linarith only [Nat.cast_nonneg (α:=ℝ) m])
  have h₂ := pow_le_pow_right₀ (show 1 ≤ k by linarith only [hk]) (by decide : 3 ≤ 10)
  have h₃ := (log_le_log_iff (by positivity : (0:ℝ) < m) (by exact_mod_cast I.pos i)).mp
    (h₁.trans (hl.trans (h₂.trans (hi i))))
  exact_mod_cast h₃

end DK
end FourTerm
