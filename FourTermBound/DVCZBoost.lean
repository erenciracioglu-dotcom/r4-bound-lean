module

public import FourTermBound.AEAmplify

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
variable {G : Type} {X : Finset G} {F W : G → G → ℝ}
  {b c δ : ℝ} {k n : ℕ}

namespace Amplify

def term (X : Finset G) (F : G → G → ℝ) (c : ℝ) (i j : ℕ) :=
  pairSum X X (fun x y => F x y ^ i * (c + F x y)^j)

lemma rec_step (X : Finset G) (F : G → G → ℝ) (c : ℝ) (i j : ℕ) :
    term X F c i (j+1) = c*term X F c i j + term X F c (i+1) j := by
  unfold term pairSum
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable (h : ∀ n : ℕ, 0 ≤ pairSum X X (fun x y => F x y ^ n)) (hc : 0 ≤ c)
include h hc
lemma nonneg (i j : ℕ) : 0 ≤ term X F c i j := by
  induction j generalizing i with
  | zero => simpa only [term,pow_zero,mul_one] using h i
  | succ j ih =>
    rw [rec_step]
    exact add_nonneg (mul_nonneg hc (ih _)) (ih _)

lemma base (i j k : ℕ) : c^k * term X F c i j ≤ term X F c i (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc,rec_step]
    exact (mul_le_mul_of_nonneg_left ih hc).trans (le_add_of_nonneg_right (nonneg h hc _ _))

lemma single (hc' : c ≤ 1) (i j k : ℕ) :
    k*c^k * term X F c (i+1) j ≤ term X F c i (j+k) := by
  induction k with
  | zero => simpa using nonneg h hc i j
  | succ k ih =>
    rw [← Nat.add_assoc,rec_step,Nat.cast_succ,add_mul,add_mul,one_mul,pow_succ']
    apply add_le_add
    · convert mul_le_mul_of_nonneg_left ih hc using 1
      ring
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg hc _) hc') (nonneg h hc _ _)).trans
        (base h hc _ _ k)

lemma block (hc' : c ≤ 1) (i k n : ℕ) :
    (k*c^k)^n*c*pairSum X X (fun x y => F x y^(i+n)) ≤ term X F c i (k*n+1) := by
  induction n generalizing i with
  | zero =>
    simpa only [Nat.add_zero,Nat.mul_zero,Nat.zero_add,pow_zero,one_mul,term,mul_one,pow_one]
      using base h hc i 0 1
  | succ n ih =>
    rw [show k*(n+1)+1 = k*n+1+k by ring,show i+(n+1) = i+1+n by omega]
    apply le_trans _ (single h hc hc' i _ k)
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (i+1))
      (show 0 ≤ (k:ℝ)*c^k by positivity))
    exact (by ring : _ = _).le

end Amplify
end CZ
end FourTerm
