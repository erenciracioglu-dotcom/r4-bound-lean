module

public import FourTermBound.DVCZPad
public import FourTermBound.DVCZReturn

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

namespace Span
variable (hS : Span a L H ρ m)
include hS

lemma core_pos (hr : 0 < r) : 0 < r-r/H := by
  apply sub_pos.mpr
  rw [div_lt_iff₀ hS.hp]
  exact lt_mul_of_one_lt_right hr (by linarith only [hS.ho])

lemma tensor_control (hd : size Γ ≤ L^3) (hr : Reg (together Γ m) r) :
    size (ball Γ r) ≤ 2*size (core Γ r H) := by
  have hu := (div_le_iff₀ hS.hp).mp (hS.tensor_slack hd)
  have hh : r/H ≤ slack (together Γ m)*r := by
    rw [div_le_iff₀ hS.hp]
    linarith only [mul_le_mul_of_nonneg_right hu hr.pos.le]
  have he := size_mono (ball_mono (together Γ m)
    (sub_le_sub_left hh r))
  have hf := size_mono (ball_mono (together Γ m)
    (le_add_of_nonneg_right (mul_nonneg (slack_pos (together Γ m)).le hr.pos.le) :
    r ≤ r+slack (together Γ m)*r))
  have hg : size (ball (together Γ m) r) ≤ 2*size (ball (together Γ m) (r-r/H)) := by
    linarith only [he,hf,hr.reg,size_nonneg (ball (together Γ m) (r-r/H))]
  rw [together_ball,together_ball,copies_size,copies_size] at hg
  apply le_of_pow_le_pow_left₀ hS.copies.ne' (mul_nonneg (by norm_num) (size_nonneg _))
  rw [mul_pow]
  exact hg.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num) hS.copies.ne') (pow_nonneg (size_nonneg _) _))

lemma ratio_near (hd : size Γ ≤ L^3) (hr : Reg (together Γ m) r) :
    (sample Γ (H^2/r) (r-r/H)).Near (ball Γ r)
      (exp (-H)*size (univ : Finset G)/volume Γ (H^2/r) (r-r/H)) := by
  have h := sample_near (div_nonneg (sq_nonneg H) hr.pos.le) hr.pos.le
    (hS.core_pos hr.pos).le (hS.tensor_control hd hr)
  have hp := hS.hp
  have hs := hr.pos
  rwa [show -(H^2/r)*(r-(r-r/H)) = -H by field_simp; ring] at h

lemma stable (hr : 0 < r) (hv : V ⊆ ball Γ (r/H^3)) :
    Stable (sample Γ (H^2/r) (r-r/H)).pair V (exp (2/H)) := by
  have hp := hS.hp
  apply stable_pair (by positivity) (by positivity) hv
  field_simp
  linarith only
end Span

end CZ
end FourTerm
