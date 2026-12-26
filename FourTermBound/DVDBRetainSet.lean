module

public import FourTermBound.DVDBTransform
public import FourTermBound.DVDBWidth

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ ShiftRoth DC Grid
open scoped ComplexConjugate
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p v t ε : ℝ}
variable {A C U P Z : Finset G} {m n : ℕ}
variable {x y h : G}
variable {φ : Vec m → ℝ} {γ : G → Vec m} {χ : CharG G} {T f g : G → ℝ}

variable {d : G → ℝ} {Ω : Finset (CharG G)}

def significant (a p : ℝ) (d : G → ℝ) (χ : CharG G) :=
  exp (-300*a*p) < ‖transform d χ‖

def retainSet (a p : ℝ) (d : G → ℝ) (Z : Finset G) :=
  univ.filter (fun χ => significant a p d χ ∧ 1/2 ≤ ‖spec Z χ‖)

lemma transform_blend (U : Finset G) (f : G → ℝ) (χ : CharG G) :
    transform (blend U f) χ = transform f χ * spec U χ := by
  rw [transform,coeff_blend,transform,div_mul_eq_mul_div]

lemma transform_repeat (Z : Finset G) (T : G → ℝ) (χ : CharG G) (n : ℕ) :
    transform (repeatAvg Z T n) χ = transform T χ * (spec Z χ)^n := by
  rw [transform,coeff_repeat,transform,div_mul_eq_mul_div]

lemma transform_diff (U Z : Finset G) (T : G → ℝ) (n : ℕ) (χ : CharG G) :
    ‖transform (fun x => blend U (repeatAvg Z T n) x-repeatAvg Z T n x) χ‖ =
      ‖transform T χ‖ * ‖spec Z χ‖^n * ‖spec U χ-1‖ := by
  have he (f g : G → ℝ) : transform (fun x => f x - g x) χ =
      transform f χ - transform g χ := by
    rw [transform,coeff_sub,sub_div]; rfl
  rw [he,transform_blend,transform_repeat,← mul_sub_one]
  simp only [norm_mul,norm_pow]

lemma oscillation (hu : U.Nonempty) (χ : CharG G) : ‖spec U χ-1‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  linarith only [spec_bound hu χ]

lemma small_factor (a p : ℝ) (hx : 0 ≤ b) (hb : b ≤ 1/2) :
    b^⌈1000*a*p⌉₊ ≤ exp (-300*a*p) := by
  have hh : (1:ℝ)/2 ≤ exp (-(1/2)) := by linarith only [add_one_le_exp (-(1/2))]
  apply (pow_le_pow_left₀ hx (hb.trans hh) _).trans
  rw [← exp_nat_mul]
  exact exp_monotone (by
    linarith only [Nat.le_ceil (1000*a*p),
      Nat.cast_nonneg (α:=ℝ) ⌈1000*a*p⌉₊])

end DB
end FourTerm
