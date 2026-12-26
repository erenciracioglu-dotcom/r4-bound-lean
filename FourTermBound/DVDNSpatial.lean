module

public import FourTermBound.DVScales
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

/-- The common half-width in DN §2, and the original diagonal center. -/
def jitter (τ : ℝ) (n : ℕ) := τ/(1000*(n+32:ℝ))
def old (τ : ℝ) (n : ℕ) := τ/(4*(n:ℝ))

abbrev Draw (n : ℕ) := Fin n → Fin n → ℤ
abbrev RealSquare (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- δ i is the normalized mesh T/H_i. The entries in X and Y are
the two independent integer samples for each kernel column. -/
def Inside (τ c : ℝ) (δ : Fin n → ℝ) (X Y : Draw n) :=
  ∀ i j, |δ i * (X i j:ℝ) - (if i = j then c else 0)| < jitter τ n ∧
    |δ i * (Y i j:ℝ)| < jitter τ n

def spatial (δ : Fin n → ℝ) (X Y : Draw n) : RealSquare n :=
  Matrix.of fun i j => δ i * ((X i j + Y i j:ℤ):ℝ)

lemma jitter_pos (ht : 0 < τ) : 0 < jitter τ n := by unfold jitter;positivity

lemma gap (ht : 0 < τ) (hn : 512 ≤ n) : old τ n / (n-1:ℝ) < jitter τ n := by
  have h : (512:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith only [h]
  rw [old,jitter,div_div]
  apply div_lt_div_of_pos_left ht (by positivity)
  nlinarith only [h,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]

lemma weight (ht : 0 < τ) (hn : 512 ≤ n) {a : ℝ} (ha : 0 < a)
    (hm : (n:ℝ)*a ≤ jitter τ n) :
    ∃ k : ℤ, 0 ≤ a*k ∧ a*k < jitter τ n ∧ |(n-1:ℝ)*(a*k)-old τ n| < jitter τ n := by
  let u := old τ n / (n-1:ℝ)
  let k := ⌊u/a⌋
  have h : (512:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith only [h]
  have hu : 0 < u := by
    have h₁ : 0 < (n:ℝ) := by linarith only [h]
    unfold u old
    positivity
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (div_nonneg hu.le ha.le)
  have hl : a*k ≤ u := (le_div_iff₀' ha).mp (Int.floor_le _)
  have he : u < a*((k:ℝ)+1) := (div_lt_iff₀' ha).mp (Int.lt_floor_add_one _)
  have he' : ((n:ℝ)-1)*u = old τ n := mul_div_cancel₀ _ hp.ne'
  refine ⟨k,by positivity,hl.trans_lt (gap ht hn),?_⟩
  have hi := mul_lt_mul_of_pos_left he hp
  have hj := mul_le_mul_of_nonneg_left hl hp.le
  rw [abs_lt]
  constructor <;> linarith only [he',hi,hj,ha,hm,jitter_pos (n:=n) ht]

end DN
end FourTerm
