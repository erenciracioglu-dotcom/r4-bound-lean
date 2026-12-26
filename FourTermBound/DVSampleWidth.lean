module

public import FourTermBound.DVTrimPaths

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {H u : ℕ} {ε X Y : ℝ}

def width (N : ℕ) (ε : ℝ) (H : ℕ) := ⌊ε * H / (32*(N:ℝ))⌋₊
def widths (I : Box) (N : ℕ) (ε : ℝ) := fun i => width N ε (I.H i)


lemma floor_large (hx : 1 ≤ X) (h : 2*X ≤ Y) : X ≤ ⌊Y⌋₊ := by
  linarith only [hx,h,Nat.lt_floor_add_one Y]

lemma upper (he : 0 ≤ ε) (hn : 0 < N) (H : ℕ) :
    32*(N:ℝ)*width N ε H ≤ ε*H := by
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma lower_raw (he : 64*exp (-b) ≤ ε) (hn : 0 < N) (H : ℕ)
    (hx : 1 ≤ exp (-b)*(H:ℝ)/N) :
    exp (-b)*(H:ℝ)/N ≤ width N ε H := by
  apply floor_large hx
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) H)]

lemma margin (hn : 0 < N) (hb : b ≤ log N)
    (hh : (N:ℝ)^100 ≤ H) : (N:ℝ)^66 ≤ exp (-b)*(H:ℝ)/N := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hu : (N:ℝ)⁻¹ ≤ exp (-b) := by
    rw [exp_neg]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      ((le_log_iff_exp_le (by positivity)).mp hb)
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul hu hh (by positivity) (exp_pos _).le) (Nat.cast_nonneg _))
  field_simp
  exact one_le_pow₀ hp

end DI.Sample
end FourTerm
