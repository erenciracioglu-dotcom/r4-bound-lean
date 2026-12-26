module

public import FourTermBound.DVTransport
public import FourTermBound.DVShiftLength

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

variable {P : Pivots a k} {i : Fin a} {K : Pair d} {u : Pt k} {ν : Vec a}

lemma alignment_error {x y z t : ℝ} (hb : 100 ≤ b)
    (hx : x ≤ exp (b^13)) (hy : y ≤ exp (b^32)) (hz : exp (b^100) ≤ z)
    (h : 4*t*exp (-(b^12)) ≤ x*(2*exp (-(10*b^24))) + 8*(2*exp (-(8*b^24))) + 2*y/z) :
    t ≤ exp (-(b^20)) := by
  have hu : 1 ≤ b := by linarith only [hb]
  have h₁ := pow_le_pow_right₀ hu (by decide : 13 ≤ 20)
  have h₂ := pow_le_pow_right₀ hu (by decide : 12 ≤ 13)
  have h₃ := le_self_pow₀ hu (by decide : (12:ℕ) ≠ 0)
  have h₄ := power_step hb (by decide : 20 < 24)
  have h₅ := pow_le_pow_right₀ hu (by decide : 24 ≤ 32)
  have h₆ := power_step hb (by decide : 32 < 100)
  have he : 2 ≤ exp b := by linarith only [hb,add_one_le_exp b]
  let E := exp (-(b^20))*exp (-(b^12))
  have hA : x*(2*exp (-(10*b^24))) ≤ E := by
    apply le_trans (mul_le_mul hx (mul_le_mul_of_nonneg_right he (exp_pos _).le)
      (by positivity) (exp_pos _).le)
    unfold E
    simp only [← exp_add,exp_le_exp]
    linarith only [hb,h₁,h₂,h₃,h₄]
  have hB : 8*(2*exp (-(8*b^24))) ≤ E := by
    apply le_trans (mul_le_mul
      (show 8 ≤ exp b by linarith only [hb,add_one_le_exp b])
      (mul_le_mul_of_nonneg_right he (exp_pos _).le) (by positivity) (exp_pos _).le)
    unfold E
    simp only [← exp_add,exp_le_exp]
    linarith only [hb,h₁,h₂,h₃,h₄]
  have hC : 2*y/z ≤ E := by
    rw [div_le_iff₀ ((exp_pos _).trans_le hz)]
    apply le_trans (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2))
    apply le_trans (mul_le_mul_of_nonneg_right he (exp_pos _).le)
    apply le_trans _ (mul_le_mul_of_nonneg_left hz (show 0 ≤ E by unfold E; positivity))
    unfold E
    simp only [← exp_add,exp_le_exp]
    linarith only [hb,h₁,h₂,h₃,h₄,h₅,h₆]
  apply le_of_mul_le_mul_right _ (exp_pos (-(b^12)))
  change _ ≤ E
  linarith only [hA,hB,hC,h,show 0 ≤ E by unfold E; positivity]

theorem Common.error (hk : Common R U F g P b i K) (hp : Spans R U F g b (b^12) P)
    (h : Input C b R U F N) (hb : 100 ≤ b) (ho : Observed R U F g b (b^12) u ν) :
    |residual (denom P K U * delta P u ν i)| ≤ exp (-(b^20)) := by
  obtain ⟨T,ht,hc⟩ := ho
  let f := testWave R U g u T ν
  let θ := (U.step:ℝ)*K.h*delta P u ν i
  have hf (x) : ‖f x‖ ≤ 1 := ht.wave_cap _ _
  have he (x : Pt n) (hx : x ∈ U.box.sites) :
      ‖f (x+steps P K • axis (R.r i)) - f x * wave (denom P K U * delta P u ν i)‖ ≤
        (repeats P:ℝ)*(2*exp (-(10*b^24))) + 8*(2*exp (-(8*b^24))) := by
    have h₁ := repeated_error (θ:=θ) (ε:=exp (-(8*b^24))) hp.ne
      (difference_affine R U F g K u ν i) hf (hk.motion h hb ht ν) x
      (fun _ hm => hk.adjusted hp h hb ⟨T,ht,hc⟩ (hk.inside hp h hb hx hm))
    have h₂ : (denom P K U:ℝ)*delta P u ν i = (repeats P:ℝ)*θ := by
      rw [denom,steps,Nat.cast_mul,Nat.cast_mul]
      unfold θ
      ring
    rw [steps,mul_smul,h₂]
    exact h₁
  exact alignment_error hb (hp.repeats_le hb) (hk.steps_le hp hb) (linear_long h hb i)
    (almost_period (I:=U.box) (f:=f) (i:=R.r i) (m:=steps P K) hf hc he)

end DJ
end FourTerm
