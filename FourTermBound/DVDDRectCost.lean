module

public import FourTermBound.DVDDCharge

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


namespace Rect
variable {l : ℝ}

open Volume
variable {ω : Vec (J.n+d)}

structure Size (J : Box) (d : ℕ) (l R : ℝ) : Prop where
  one : 1 ≤ l
  dim : ((J.n+d:ℕ):ℝ) ≤ l
  le : l ≤ R
  big : 100 ≤ R
  long : J.Long (30000*l^3*R)

variable (a₀ : Size J d l R)
include a₀

lemma Size.pos : 0 < R := by linarith only [a₀.big]
lemma Size.unit : 0 < l := by linarith only [a₀.one]

lemma Size.low : R ≤ l*R := le_mul_of_one_le_left a₀.pos.le a₀.one

lemma Size.mid : l*R ≤ l^2*R := by
  rw [sq,mul_assoc]
  exact le_mul_of_one_le_left (a₀.pos.le.trans a₀.low) a₀.one

lemma Size.high : l^2*R ≤ l^3*R :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a₀.one (by decide)) a₀.pos.le

lemma Size.edge {u v : ℝ} (hu : u+v ≤ 29000*l^3*R) (i : Fin J.n) :
    exp (u+v) < J.H i := by
  have hp : 0 < (J.H i:ℝ) := by exact_mod_cast J.pos i
  rw [← lt_log_iff_exp_lt hp]
  linarith only [a₀.long i,hu,a₀.high,a₀.mid,a₀.low,a₀.pos]

lemma Size.initial (h : (∏ i, ω i)*(J.sites.card:ℝ) ≤ 4^(J.n+d)) :
    charge J d ω ≤ exp (5*l*R) := by
  have hn := a₀.dim
  let n := J.n+d
  have ha : (n.factorial:ℝ) ≤ exp ((n:ℝ)*n) := by
    rw [exp_nat_mul]
    apply le_trans (by exact_mod_cast Nat.factorial_le_pow n : (n.factorial:ℝ) ≤ (n:ℝ)^n)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (n:ℝ)]) _
  have hc : (4:ℝ)^n ≤ exp ((n:ℝ)*4) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 4]) _
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  apply (mul_le_mul ha hc (by positivity) (by positivity)).trans
  rw [← exp_add,exp_le_exp]
  change (n:ℝ) ≤ _ at hn
  have ht : (n:ℝ)*n ≤ l*R := mul_le_mul hn (hn.trans a₀.le)
    (Nat.cast_nonneg _) a₀.unit.le
  linarith only [ht,hn,a₀.le,a₀.low]

lemma Size.fee {u v : ℝ} (hc : charge J d ω ≤ exp (5*l*R))
    (hp : 0 ≤ u) (hv : l*u+5*l*R ≤ v) :
    exp (((J.n+d:ℕ):ℝ)*u)*charge J d ω ≤ exp v := by
  apply (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right a₀.dim hp) _).trans hv

end Rect
end DD
end FourTerm
