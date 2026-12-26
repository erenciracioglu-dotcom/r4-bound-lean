module

public import FourTermBound.DVDNInto
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

def cover (p : ℕ) (w : ℝ) : ℕ := (Icc 1 (modulusLimit (budget p w))).lcm id

lemma cover_pos (p : ℕ) (w : ℝ) : 0 < cover p w := by
  apply Nat.pos_of_ne_zero
  exact lcm_ne_zero_iff.mpr fun _ hi => Nat.ne_of_gt (mem_Icc.mp hi).1

lemma cover_dvd {q : ℕ} (hq : 0 < q) (hle : q ≤ modulusLimit (budget p w)) :
    q ∣ cover p w :=
  dvd_lcm (f:=id) (mem_Icc.mpr ⟨hq,hle⟩)

lemma cover_prime {q : ℕ} (hq : q.Prime) (h : q ∣ cover p w) :
    q ≤ modulusLimit (budget p w) :=
  hq.dvd_factorial.mp (dvd_trans h (lcm_dvd (fun _ hi =>
    Nat.dvd_factorial (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)))

lemma step_dvd (Z : Window A) : Z.V.step ∣ cover p w := by
  have hb := A.big.trans (budget_ge p w)
  have hb' : 1 ≤ budget p w := by linarith only [hb]
  apply cover_dvd Z.V.positive
  have hz := Z.fits.step.trans ((exp_monotone ((budget_ge p w).trans
    (le_self_pow₀ hb' (by decide : (60000:ℕ) ≠ 0)))).trans (modulus_lower hb'))
  exact_mod_cast hz

lemma right_dvd (hb : 100 ≤ B p) {q : ℕ} (hq : 0 < q) (hd : (q:ℝ) ≤ DS.leftPrice p w) :
    q^2 ∣ cover p w := by
  have ht := hb.trans (budget_ge p w)
  have hr : 100 ≤ returnScale (budget p w) :=
    ht.trans (le_self_pow₀ (by linarith only [ht]) (by decide))
  have aux {x : ℝ} (h : 100 ≤ x) :
      2*x^(10^8:ℕ) ≤ x^(10^12:ℕ) :=
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by linarith only [h]) _)).trans
      (power_step h (by decide))
  apply cover_dvd (by positivity)
  have hh : (q:ℝ)^2 ≤ (modulusLimit (budget p w):ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) hd 2).trans
    rw [DS.leftPrice,← Real.exp_nat_mul,Nat.cast_ofNat]
    exact (exp_monotone (aux hr)).trans (Nat.le_ceil _)
  exact_mod_cast hh

end DN
end FourTerm
