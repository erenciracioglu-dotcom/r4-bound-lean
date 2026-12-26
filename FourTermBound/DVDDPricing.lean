module

public import FourTermBound.DVDDCollect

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

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

variable {c : Vec d} {a : Pt J.n} {p : Pt d}

variable {h u : Pt J.n} {v : Pt d} {M : ℕ}

variable {R : ℝ}

lemma lifts_price (hd : (d:ℝ) ≤ R) : (2:ℝ)^d ≤ exp R := by
  have hh : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  apply (pow_le_pow_left₀ (by norm_num) hh d).trans
  rw [← exp_nat_mul,mul_one]
  exact exp_monotone hd

lemma total_cost (hd : (d:ℝ) ≤ R) (hr : 100 ≤ R) :
    cost 32 d R (2*exp (-(10*R))) + (2:ℝ)^d*exp (-(4*R)) < exp (-R) := by
  have h₁ := lifts_price hd
  have h₂ : exp R * exp (-(10*R)) ≤ exp (-(3*R)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [hr]
  have h₃ : exp R * exp R * exp (-(10*R)) ≤ exp (-(3*R)) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hr]
  have h₄ : exp R * exp (-(4*R)) ≤ exp (-(3*R)) := by
    rw [← exp_add,exp_le_exp]
    linarith
  have h₅ : 133 * exp (-(3*R)) < exp (-R) := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (by linarith only [hr,add_one_le_exp (2*R)] : 133 < exp (2*R)) (exp_pos _))
    rw [← exp_add,exp_le_exp]
    linarith
  unfold cost
  norm_num
  linarith only [h₂,h₃,h₄,h₅,mul_le_mul_of_nonneg_right h₁ (exp_pos (-(10*R))).le,
    mul_le_mul_of_nonneg_right h₁ (exp_pos (-(4*R))).le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (exp_pos R).le)
      (exp_pos (-(10*R))).le]

structure Length (s R : ℝ) (N : ℕ) : Prop where
  pos : 0 < N
  long : 20*(4*R) ≤ log N
  bound : (N:ℝ)*s ≤ exp (-(10*R))
  large : exp (-(10*R)) ≤ 2*((N:ℝ)*s)

theorem length_exists (hr : 100 ≤ R) (hs : 0 < s) (he : s ≤ exp (-(100*R))) :
    ∃ N, Length s R N := by
  let H := exp (-(10*R))/s
  have h₁ : 2 * exp (20*(4*R)) ≤ H := by
    have ha : 2 ≤ exp R := by linarith only [hr,add_one_le_exp R]
    apply (mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans
    rw [le_div_iff₀ hs]
    apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hr]
  let N := ⌊H⌋₊
  have hl : H < (N:ℝ)+1 := Nat.lt_floor_add_one H
  have hm : 1 ≤ exp (20*(4*R)) := one_le_exp (by positivity)
  have hn : exp (20*(4*R)) ≤ (N:ℝ) := by linarith only [h₁,hl,hm]
  have hp : 0 < (N:ℝ) := (exp_pos _).trans_le hn
  refine ⟨N,by exact_mod_cast hp,(le_log_iff_exp_le hp).mpr hn,?_,?_⟩
  · exact (le_div_iff₀ hs).mp (Nat.floor_le (by unfold H; positivity : 0 ≤ H))
  rw [← mul_assoc,← div_le_iff₀ hs]
  change H ≤ _
  linarith only [hm,hn,hl]

end DD
end FourTerm
