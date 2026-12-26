module

public import FourTermBound.DVReturnDI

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

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

variable {C D : ℕ} {z α β : ℝ} {A : Item}
open Cover


variable {r : ℝ}

def base (D n : ℕ) (t : ℝ) := (D:ℝ)*(2+n+complexity t)
def scaleAt (D n : ℕ) (t : ℝ) := base D n t ^ 2000
def constant (D : ℕ) := D^(10^10:ℕ)

structure Ready (D : ℕ) (c : ℝ) : Prop where
  size : 1000000 ≤ D
  sides : 100+((3*Nat.factorial 32:ℕ):ℝ)*2 ≤ (D:ℝ)
  reserve : exp (-(D:ℝ)) ≤ c

lemma from_data (hd : 1000000 ≤ D) (n : ℕ) (t : ℝ) :
    (D:ℝ) ≤ base D n t ∧ 2+n+complexity t ≤ base D n t := by
  have hp : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hh : 1 ≤ 2+(n:ℝ)+complexity t := by
    linarith only [complexity_lower t,Nat.cast_nonneg (α:=ℝ) n]
  exact ⟨le_mul_of_one_le_right (Nat.cast_nonneg _) hh,
    le_mul_of_one_le_left (zero_le_one.trans hh) hp⟩

lemma cost_bound (hr : 100 ≤ r) : 8*r ≤ r^2000 := by
  have hp : 1 ≤ r := by linarith only [hr]
  linarith only [pow_le_pow_right₀ hp (by decide : (2:ℕ) ≤ 2000),
    mul_le_mul_of_nonneg_right (show 8 ≤ r by linarith only [hr]) (zero_le_one.trans hp)]

lemma power_bound (hr : 100 ≤ r) : 4*(r^225)^6 ≤ r^2000 := by
  rw [← pow_mul]
  have hp : 1 ≤ r := by linarith only [hr]
  apply (mul_le_mul_of_nonneg_right (show 4 ≤ r by linarith only [hr])
    (pow_nonneg (zero_le_one.trans hp) _)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hp (by decide)

lemma small_cost (hd : 1000000 ≤ D) (n : ℕ) (t : ℝ) :
    localCost D t ^ 6 ≤ scaleAt D n t / 4 := by
  have hh : 100 ≤ base D n t :=
    (show 100 ≤ (D:ℝ) by exact_mod_cast (show 100 ≤ D by omega)).trans (from_data hd n t).1
  have hp : 0 ≤ complexity t := by linarith only [complexity_lower t]
  have he : (D:ℝ)*(2+complexity t) ≤ base D n t :=
    mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α:=ℝ) n]) (Nat.cast_nonneg _)
  apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) he 225) 6).trans
  rw [scaleAt]
  linarith only [power_bound hh]

lemma from_mean (ht : 0 < t) (ha : t/2 ≤ α) : exp (-complexity t) ≤ α := by
  apply le_trans _ ha
  apply (exp_monotone (neg_le_neg (show log (2/t) ≤ complexity t from le_max_right _ _))).trans
  rw [exp_neg,exp_log (by positivity),inv_div]

lemma power_identity (D n : ℕ) (t : ℝ) :
    scaleAt D n t ^ 5000000 = separate (constant D) n t := by
  rw [scaleAt,← pow_mul,separate,constant,base,mul_pow,Nat.cast_pow]
  rfl

end DI.Sample
end FourTerm
