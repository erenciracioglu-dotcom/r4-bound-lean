module

public import FourTermBound.DVDCProfitBound

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

variable {x y z : Residue J} {a b : ℕ} {μ : Residue J → ℝ}

variable {H L : ℝ}

open DI DI.Cover
variable {D : ℕ} {g : Residue J → ℝ}

open Grid
variable {u v U φ : Residue J → ℝ} {χ : Residue J → ℂ} {p R A : ℝ}

variable {w : ℝ}

def price (A v : ℝ) := A*v^4*log (2*v)
def charge (A H : ℝ) := 4*A*(20*H)^8*(100*H)

lemma log_half (hw : 2 ≤ w) : 1/2 ≤ log (2*w) := by
  have hx := log_le_sub_one_of_pos (show 0 < (2*w)⁻¹ by positivity)
  rw [log_inv,← one_div] at hx
  linarith only [hx,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ 2*w by linarith only [hw])]

lemma log_depth (hh : 2 ≤ H) (hw : 2 ≤ w) :
    log (2*depth H (2*w)) ≤ 100*H*log (2*w) := by
  have he : 2*depth H (2*w) = 2*(10*H)^2*(2*w)^2 := by unfold depth; ring
  rw [he,log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow,Nat.cast_ofNat]
  linarith only [log_le_sub_one_of_pos (show 0 < 10*H by positivity),
    log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),hh,
    mul_le_mul_of_nonneg_left (log_half hw) (show 0 ≤ H by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ log (2*w) by linarith only [log_half hw])]

lemma price_fmt (hh : 2 ≤ H) (hw : 2 ≤ w) (hA : 4 ≤ A) (hd : charge A H ≤ D) :
    4*price A (depth H (2*w)) ≤ fmt D w 8 1 := by
  have hp : 0 ≤ log (2*w) := by linarith only [log_half hw]
  rw [price,fmt,pow_one]
  calc
    _ ≤ 4*(A*depth H (2*w)^4 * (100*H*log (2*w))) := by
      gcongr
      exact log_depth hh hw
    _ = charge A H*w^8*log (2*w) := by unfold depth charge; ring
    _ ≤ _ := by gcongr

lemma fmt_order (D : ℕ) (hw : 2 ≤ w) : fmt D w 8 1 ≤ fmt D w 120 18 := by
  have hp : 0 ≤ log (2*w) := by linarith only [log_half hw]
  have hv : 1 ≤ w*log (2*w) := by
    linarith only [mul_le_mul hw (log_half hw) (by norm_num) (by positivity)]
  have hu : 1 ≤ w^95*(w*log (2*w))^17 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [hw])) (one_le_pow₀ hv)
  apply (le_mul_of_one_le_right (show 0 ≤ fmt D w 8 1 by unfold fmt; positivity) hu).trans_eq
  unfold fmt
  ring

end DC
end FourTerm
