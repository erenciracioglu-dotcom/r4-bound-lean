module

public import FourTermBound.DVForecast
public import FourTermBound.DVReindex
public import FourTermBound.DVFiniteLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI

variable {I : Box} {b t δ : ℝ} {C : ℕ}

/-- The short-list version of DI has log costs at most b/100.
The mesh uses a small fraction of the free margin up to b. -/
def grain (b : ℝ) (H : ℕ) := ⌈(H:ℝ)*exp (-(b/2))⌉₊
def lossRate (b : ℝ) := exp (-(b/4))

variable {H l : ℕ}

lemma grain_pos (b : ℝ) (hH : 0 < H) : 0 < grain b H :=
  Nat.ceil_pos.mpr (by positivity)

lemma grain_ge (b : ℝ) (H : ℕ) : (H:ℝ)*exp (-(b/2)) ≤ grain b H := Nat.le_ceil _

lemma grain_le (hb : 100 ≤ b) (hl : 3*b ≤ log H) (hH : 0 < H) :
    (grain b H:ℝ) ≤ 2*(H*exp (-(b/2))) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  have h₁ : exp (b/2) ≤ H := (le_log_iff_exp_le hp).mp (by linarith only [hb,hl])
  have h₂ : 1 ≤ (H:ℝ)*exp (-(b/2)) := by
    rw [exp_neg,← div_eq_mul_inv]
    exact (one_le_div (exp_pos _)).mpr h₁
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (H:ℝ)*exp (-(b/2)))).le.trans
    (by linarith only [h₂])

lemma loss_small (hb : 100 ≤ b) : lossRate b ≤ 1/4 := by
  rw [lossRate,exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by linarith only [hb,add_one_le_exp (b/4)])

lemma grain_loss (hb : 100 ≤ b) (hl : 3*b ≤ log H) (hH : 0 < H)
    (hlen : (H:ℝ)*exp (-(b/100)) ≤ l) :
    2*(grain b H:ℝ) ≤ lossRate b*l := by
  have h₄ : 4*exp (-(b/2)) ≤ lossRate b*exp (-(b/100)) := by
    apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 4] : 4 ≤ exp 4)
      (exp_pos _).le).trans
    rw [lossRate,← exp_add,← exp_add,exp_le_exp]
    linarith only [hb]
  have hh := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) H)
  have he := mul_le_mul_of_nonneg_left hlen (show 0 ≤ lossRate b from (exp_pos _).le)
  linarith only [hh,he,grain_le hb hl hH]

lemma grain_tiny (hb : 100 ≤ b) (hl : 3*b ≤ log H) (hH : 0 < H)
    (hlen : (H:ℝ)*exp (-(b/100)) ≤ l) : 4*grain b H ≤ l := by
  have hh := mul_le_mul_of_nonneg_right (loss_small hb) (Nat.cast_nonneg (α:=ℝ) l)
  have he : 4*(grain b H:ℝ) ≤ l := by linarith only [hh,grain_loss hb hl hH hlen,Nat.cast_nonneg (α:=ℝ) l]
  exact_mod_cast he

end DI
end FourTerm
