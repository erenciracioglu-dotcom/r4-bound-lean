module

public import FourTermBound.DVDNInterval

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

/-- A block of the original long progressions in DR. The common
step is q. The last point is strictly below T. -/
structure LongSlice (p q n : ℕ) where
  start : Fin n → ℕ
  len : Fin n → ℕ
  positive : 0 < q
  small : (q:ℝ) ≤ exp (B p)
  length : ∀ j, (T p:ℝ)*exp (-B p) ≤ len j
  last : ∀ j, start j + len j * q < T p + q

namespace LongSlice
variable (J : LongSlice p q n)

def width (j : Fin n) := (J.len j:ℝ)*q/T p
def left (j : Fin n) := ((J.start j:ℝ)-(q:ℝ)/2)/T p
def param (x : Fin n → ℝ) (j : Fin n) := J.left j + J.width j*x j

include J in
lemma step_le (hb : 100 ≤ B p) : (q:ℝ) ≤ T p := by
  apply J.small.trans
  rw [T]
  apply le_trans _ (Nat.le_ceil _)
  rw [exp_le_exp]
  exact (E_size hb).1.trans (le_self_pow₀ (by linarith only [(E_size hb).1,hb]) (by decide))

lemma lo (j : Fin n) : exp (-B p) ≤ J.width j := by
  rw [width,le_div_iff₀ (time_pos p),mul_comm (exp _)]
  exact (J.length j).trans (le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast (show 1 ≤ q from J.positive)))

lemma stop (j : Fin n) :
    (J.start j:ℝ) + J.len j * (q:ℝ) ≤ T p + (q:ℝ) := by exact_mod_cast (J.last j).le

lemma hi (hb : 100 ≤ B p) (j : Fin n) : J.width j ≤ 2 := by
  rw [width,div_le_iff₀ (time_pos p)]
  linarith only [J.stop j,J.step_le hb,Nat.cast_nonneg (α:=ℝ) (J.start j)]

lemma range (hb : 100 ≤ B p) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (j : Fin n) :
    |J.param x j| ≤ 2 := by
  have hw := (exp_pos _).trans_le (J.lo j)
  have hlo : -1 ≤ J.left j := by
    rw [left,le_div_iff₀ (time_pos p)]
    linarith only [J.step_le hb,Nat.cast_nonneg (α:=ℝ) (J.start j),time_pos p]
  have hhi : J.left j + J.width j ≤ 2 := by
    rw [left,width,← add_div,div_le_iff₀ (time_pos p)]
    linarith only [J.stop j,J.step_le hb,time_pos p]
  rw [param,abs_le]
  constructor
  · linarith only [hlo,mul_nonneg hw.le (hx j).1]
  · linarith only [hhi,mul_le_of_le_one_right hw.le (hx j).2]

end LongSlice
end DN
end FourTerm
