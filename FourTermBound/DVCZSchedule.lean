module

public import FourTermBound.DVCZAdvance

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

variable {b' v : ℝ} {J : Step G}

open ShiftRoth.Pair.Optimize.Levels

structure Scheme where
  a : ℝ
  L : ℝ
  H : ℝ
  ρ : ℝ
  m : ℕ
  k : ℕ
  n : ℕ
  t : ℝ
  u : ℝ
  v : ℝ
  p : ℝ
  κ : ℝ
  σ : ℝ
  γ : ℝ
  span : Span a L H ρ m
  tune : Tune L u ρ t m k n
  low : 1 ≤ v
  mild : v ≤ u
  up : u ≤ L
  room : 2/t ≤ u
  price : 4*toll L a ≤ p
  spend : 4*L/H ≤ t
  nonneg : 0 ≤ κ
  rank : 0 ≤ σ
  rate : 0 ≤ γ
  cheap : 4*σ ≤ κ
  light : 10^9 * σ ≤ ρ * κ
  peak : 2*κ*(m*Levels.increment L) ≤ 1/(100*m)
  safe : γ ≤ ρ
  finish : 10*v ≤ γ*L
  tiny : γ*L ≤ u
  absorbed : γ*L ≤ σ*L^3

namespace Scheme
variable {S : Scheme} {i j : ℕ}

def base (S : Scheme) (i : ℕ) := (1+100*S.t) * exp (-(i:ℝ)*(4/S.H))
def amount (S : Scheme) (j : ℕ) (d : ℝ) := exp (S.v-S.γ*j+S.σ*d)
def stage (S : Scheme) (Γ : Finset (CharG G)) (r : ℝ) (i : ℕ) :=
  Cell Γ r S.L S.H S.ρ ∧ Paid 1 r (i*(30000*log S.a))

lemma old_pos (S : Scheme) (i : ℕ) : 0 < S.base i := by
  have ht := S.tune.margin.pos
  unfold base
  positivity

lemma old_le (S : Scheme) (i : ℕ) : S.base i ≤ 2 := by
  have ht := S.tune.margin.pos
  have hh := S.span.hp
  have hv := mul_le_of_le_one_right (by positivity : 0 ≤ 1+100*S.t)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg (α:=ℝ) i)) (by positivity : 0 ≤ 4/S.H)))
  exact hv.trans (by linarith only [S.tune.small])

lemma old_ge (hi : (i:ℝ) ≤ S.L) : 1+50*S.t ≤ S.base i := by
  have ht := S.tune.margin.pos
  have he : -(i:ℝ)*(4/S.H) ≥ -S.t := by
    have hg := mul_le_mul_of_nonneg_right hi
      (div_nonneg (by norm_num : (0:ℝ) ≤ 4) S.span.hp.le)
    rw [← mul_div_assoc S.L 4,mul_comm S.L 4] at hg
    rw [neg_mul]
    exact neg_le_neg (hg.trans S.spend)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_trans (add_le_add_left he 1) (add_one_le_exp _)) (show 0 ≤ 1+100*S.t by positivity))
  nlinarith only [ht,mul_le_mul_of_nonneg_right S.tune.small ht.le]

lemma shift (S : Scheme) (i : ℕ) : exp (2/S.H)^2*S.base (i+1) = S.base i := by
  unfold base
  rw [← exp_nat_mul,← mul_assoc,mul_comm _ (1+100*S.t),mul_assoc,← exp_add]
  push_cast
  congr 2
  ring

lemma descend (S : Scheme) (i : ℕ) : S.base (i+1) ≤ S.base i := by
  apply le_trans _ (S.shift i).le
  exact le_mul_of_one_le_left (S.old_pos _).le
    (one_le_pow₀ (one_le_exp (div_nonneg (by norm_num) S.span.hp.le)))
end Scheme

end CZ
end FourTerm
