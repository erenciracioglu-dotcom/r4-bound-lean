module

public import FourTermBound.DVModePhase
public import FourTermBound.DVModeFactor

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DH.Block
namespace Split
variable (G : Law d 1) (W : Law f 1)

open ScalarPartner
variable {F : Test d k} {H : Test f 1} {v : Pt 1} {V : Vec f → ℂ}

open DG
lemma dims (hb : 100 ≤ b) (hf : Data F b) (hh : Data H (b^289)) :
    ((d+f:ℕ):ℝ) ≤ b^290 := by
  rw [Nat.cast_add]
  have h : b ≤ b^289 := le_self_pow₀ (by linarith only [hb]) (by decide)
  linarith only [h,hb,hf.horiz,hh.horiz,power_room hb (by decide : 289 < 290)]

lemma product_budget (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b^290) :
    d+(exp (b^2)+exp (b^289))+2 ≤ exp (b^292) := by
  have hp : 1 ≤ b := by linarith only [hb]
  have ht : b ≤ b^290 := le_self_pow₀ hp (by decide)
  have ha : b^290+4 ≤ b^292 := by
    linarith only [hb,ht,power_room hb (by decide : 290 < 292)]
  apply le_trans _ (exp_monotone ha)
  rw [exp_add]
  linarith only [hd,ht,hb,add_one_le_exp (b^290),
    mul_le_mul_of_nonneg_left (add_one_le_exp 4) (exp_pos (b^290)).le,
    exp_monotone (pow_le_pow_right₀ hp (by decide : 2 ≤ 290)),
    exp_monotone (pow_le_pow_right₀ hp (by decide : 289 ≤ 290))]

lemma bounded_law (hb : 100 ≤ b) (hf : Data F b) (hh : Data H (b^289))
    (ht : DJ.Mode F (b^2) u T) (hr : smallRow v (exp (10*b^290))) :
    LowLaw (law F u H v) (b^292) := by
  have hp : 1 ≤ b := by linarith only [hb]
  have h₁ : b ≤ b^10 := le_self_pow₀ hp (by decide)
  have h₂ : b^10 ≤ b^290 := pow_le_pow_right₀ hp (by decide)
  have h₃ : b^289 ≤ b^290 := pow_le_pow_right₀ hp (by decide)
  have ha : smallRow u (exp (b^10)) := by simpa only [← pow_mul] using ht.small
  have hk : ((1:ℕ):ℝ) ≤ 10*b^290 := by rw [Nat.cast_one]; linarith only [h₁,h₂,hb]
  have hw := projected_low H.G v (law_height hh le_rfl) hk hr
  have hg := projected_low F.G u (law_height hf le_rfl) (hf.central.trans h₁) ha
  exact (direct_low _ _ (hg.raise (B:=30*b^290) (by linarith only [h₁,h₂,hb]))
    (hw.raise (by linarith only [h₃,h₂,h₁,hb]))).raise
    (by linarith only [h₁,h₂,hb,power_room hb (by decide : 290 < 292)])

end Split

end DD
end FourTerm
