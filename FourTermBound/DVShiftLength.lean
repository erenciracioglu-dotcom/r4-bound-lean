module

public import FourTermBound.DVCommonDifference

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

variable {P : Pivots a k} {i : Fin a} {K : Pair d}

def repeats (P : Pivots a k) := 2*P.D.natAbs
def steps (P : Pivots a k) (K : Pair d) := repeats P * K.h
def denom (P : Pivots a k) (K : Pair d) (U : Progressions n) := steps P K * U.step

lemma Common.denom_pos (hk : Common R U F g P b i K) (hp : Spans R U F g b (b^12) P) :
    0 < denom P K U :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hp.ne)) hk.positive)
    U.positive

lemma Spans.repeats_le (hp : Spans R U F g b (b^12) P) (hb : 100 ≤ b) :
    (repeats P:ℝ) ≤ exp (b^13) := by
  rw [repeats,Nat.cast_mul,Nat.cast_ofNat,show (P.D.natAbs:ℝ) = |(P.D:ℝ)| by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]]
  apply le_trans (mul_le_mul (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) hp.size
    (abs_nonneg _) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 12 < 13),one_le_pow₀
    (by linarith only [hb] : 1 ≤ b) (n:=12)]

lemma Common.steps_le (hk : Common R U F g P b i K) (hp : Spans R U F g b (b^12) P)
    (hb : 100 ≤ b) : (steps P K:ℝ) ≤ exp (b^32) := by
  rw [steps,Nat.cast_mul]
  apply le_trans (mul_le_mul (hp.repeats_le hb) hk.length (Nat.cast_nonneg _) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 31 < 32),pow_le_pow_right₀
    (by linarith only [hb] : 1 ≤ b) (by decide : 13 ≤ 31),show 0 ≤ b^13 by positivity]

lemma Common.denom_le (hk : Common R U F g P b i K) (hp : Spans R U F g b (b^12) P)
    (h : Input C b R U F N) (hb : 100 ≤ b) : (denom P K U:ℝ) ≤ exp (b^33) := by
  rw [denom,Nat.cast_mul]
  apply le_trans (mul_le_mul (hk.steps_le hp hb) h.step (Nat.cast_nonneg _) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 32 < 33),le_self_pow₀
    (by linarith only [hb] : 1 ≤ b) (by decide : (32:ℕ) ≠ 0),hb]

lemma Common.end_size (hk : Common R U F g P b i K) (hp : Spans R U F g b (b^12) P)
    (h : Input C b R U F N) (hb : 100 ≤ b) {m : ℕ} (hm : m ≤ repeats P) :
    (m:ℝ)*K.h + |(K.t:ℝ)| ≤ U.len (R.r i) := by
  have he : (m:ℝ)*K.h ≤ exp (b^32) := by
    rw [← Nat.cast_mul]
    exact le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hm)) (hk.steps_le hp hb)
  have hf := hk.base.trans (exp_monotone (pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ b)
    (by decide : 31 ≤ 32)))
  apply le_trans (add_le_add he hf)
  apply le_trans _ (linear_long h hb i)
  rw [← two_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 32 < 100),one_le_pow₀
    (by linarith only [hb] : 1 ≤ b) (n:=32)]

lemma Common.inside (hk : Common R U F g P b i K) (hp : Spans R U F g b (b^12) P)
    (h : Input C b R U F N) (hb : 100 ≤ b) {x : Pt n} (hx : x ∈ U.box.sites)
    {m : ℕ} (hm : m ≤ repeats P) :
    twice U.box (x + m • K.move R i - K.start R i) := by
  intro j
  have hh := (U.box.mem _).mp hx j
  have he : 0 ≤ (x j:ℝ) := by exact_mod_cast hh.1
  have hf : (x j:ℝ) < U.len j := by exact_mod_cast hh.2
  have h₀ := hk.end_size hp h hb hm
  change |((x + m • K.move R i - K.start R i) j:ℝ)| ≤ 2*U.len j
  rw [Pi.sub_apply,Pi.add_apply,Pair.move,Pair.start,Pi.smul_apply,Pi.smul_apply,
    Pi.smul_apply,nsmul_eq_mul,nsmul_eq_mul,zsmul_eq_mul]
  by_cases e : j = R.r i
  · subst j
    simp only [axis,Pi.single_eq_same,mul_one,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_id]
    rw [abs_le]
    have ht := abs_le.mp (le_refl |(K.t:ℝ)|)
    constructor <;> linarith only [h₀,he,hf,ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m)
      (Nat.cast_nonneg (α:=ℝ) K.h)]
  · simp [axis,e,abs_of_nonneg he]
    linarith only [he,hf]

end DJ
end FourTerm
