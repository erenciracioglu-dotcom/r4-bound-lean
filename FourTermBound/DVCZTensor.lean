module

public import FourTermBound.DVCZDown

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize ShiftRoth.Pair.Optimize.Levels
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C U P : Finset G}

variable {n m : ℕ} {δ : ℝ}

variable {x y : Fin m → G}

variable {Ξ : Finset (CharG (Fin m → G))} {K : ℝ}

lemma boost (hh : 0 ≤ δ) (hm : 1 ≤ (m:ℝ)*δ) (h : (1+δ)^n ≤ moment A U b n) :
    (109/100)^n ≤ moment (copies A m) (copies U m) (b^m) n := by
  rw [copies_moment]
  have hx : 109/100 ≤ (1+δ)^m := by
    apply le_trans _ (one_add_mul_le_pow (by linarith only [hh]) m)
    linarith only [hm]
  apply le_trans (pow_le_pow_left₀ (by norm_num) hx n)
  rw [← pow_mul,mul_comm m n,pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

omit [Fintype G] [AddCommGroup G] in
lemma density_power (hm : 0 < m) (h : exp (-(L/m)) ≤ size A/b) :
    exp (-L) ≤ size (copies A m)/b^m := by
  rw [copies_size,← div_pow]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le h m)
  rw [← exp_nat_mul,mul_neg,mul_div_cancel₀ _ (by exact_mod_cast hm.ne')]

/-- The self-correlation smoothing step with any fixed excess δ.
The initial radius is chosen regular for the tensor product. -/
theorem tensor (sc : Scale L a) (bigA : 10^450 ≤ a)
    (rk : m*size Γ ≤ 10^90 * (a^12)^9) (reg : Reg (together Γ m) r)
    (ha : A.Nonempty) (hb : 0 < b) (hd : exp (-(L/m)) ≤ size A/b)
    (hm : 0 < m) (hh : 0 ≤ δ) (he : 1 ≤ (m:ℝ)*δ)
    (hn : 10000 ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 2000*L)
    (hx : (1+δ)^n ≤ moment A (ball Γ r) b n) :
    Gain A b L m Γ r (20000*log a+log m) := by
  have ht : rankOK (together Γ m) (a^12) := (together_card Γ m).trans rk
  obtain ⟨u,hu⟩ := narrow (Moving.wider sc) ht reg
  have hz := boost hh he hx
  rw [← together_ball] at hz
  have hc := Paid.by_factor (size_nonneg _) reg.up (show (2:ℝ) ≤ L+1 by
    linarith only [add_one_le_exp L,sc.large])
  exact (moment_refine sc bigA ht reg hu (copies_ne ha m) (pow_pos hb m)
    (density_power hm hd) reg.ne Subset.rfl hc hn hn' hz).down hb hm

end CZ
end FourTerm
