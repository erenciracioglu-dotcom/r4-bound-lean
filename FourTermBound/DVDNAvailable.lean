module

public import FourTermBound.DVDNControlled

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

attribute [local irreducible] K E B P T
variable {p : ℕ} {I : Box}

variable {q : ℕ}

open Grid DT DS

lemma tau_small {b : ℝ} (hb : 100 ≤ b) : tau b ≤ 1/100 := by
  rw [tau,exp_neg,one_div]
  have hu : 1 ≤ b := by linarith only [hb]
  exact inv_anti₀ (by norm_num) (by linarith only [hb,add_one_le_exp (b^10),le_self_pow₀ hu (by decide : (10:ℕ) ≠ 0)])

lemma side_large (hb : 100 ≤ B p) (hl : I.Long (K p^10)) (i : Fin I.n) :
    100 ≤ (I.H i:ℝ) := by
  have he := hb.trans (E_size hb).1
  have hu : 1 ≤ E p := by linarith only [he]
  have hk : E p ≤ K p^10 := by
    rw [K,← pow_mul]
    exact le_self_pow₀ hu (by decide)
  exact le_trans (by linarith only [he,hk,add_one_le_exp (K p^10)] : 100 ≤ exp (K p^10))
    ((le_log_iff_exp_le (by exact_mod_cast I.pos i)).mp (hl i))

theorem Frame.available (hb : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p)
    (hl : I.Long (K p^10)) : Nonempty (Frame p I) := by
  obtain ⟨X,Y,h⟩ := nonempty_at_scale hb hn hl
  have ht : 0 < tau (B p) := exp_pos _
  refine ⟨⟨fun i => ⌊(I.H i:ℝ)/2⌋,0,X,Y,0,0,?_,?_,h.admissible,?_⟩⟩
  · intro i
    have hp : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
    have he := mul_le_mul_of_nonneg_right (tau_small hb) hp.le
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [he,side_large hb hl i,
      Int.floor_le ((I.H i:ℝ)/2),Int.lt_floor_add_one ((I.H i:ℝ)/2)]
  · intro i
    simpa using ht.le
  · intro i j
    simpa using (jitter_pos (n:=I.n) ht).le

def LongSlice.full (n : ℕ) (hb : 100 ≤ B p) : LongSlice p 1 n where
  start _ := 0
  len _ := T p
  positive := by decide
  small := by simp only [Nat.cast_one];linarith only [hb,add_one_le_exp (B p)]
  length _ := mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (by linarith only [hb]))
  last _ := by simp

end DN
end FourTerm
