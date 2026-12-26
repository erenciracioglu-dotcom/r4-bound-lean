module

public import FourTermBound.DVCZPieces

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
variable {a b x y M h d w q : ℝ}

def quart (x : ℝ) := √(√x)
def pot (a b : ℝ) := quart a * quart b

lemma quart_nn (x : ℝ) : 0 ≤ quart x := sqrt_nonneg _
lemma quart_pos (hx : 0 < x) : 0 < quart x := sqrt_pos_of_pos (sqrt_pos_of_pos hx)
lemma quart_mono (h : x ≤ y) : quart x ≤ quart y := sqrt_le_sqrt (sqrt_le_sqrt h)
lemma quart_mul (hx : 0 ≤ x) (y : ℝ) : quart (x*y) = quart x * quart y := by
  rw [quart,sqrt_mul hx,sqrt_mul (sqrt_nonneg _)]
  rfl
lemma quart_div (hx : 0 ≤ x) (y : ℝ) : quart (x/y) = quart x / quart y := by
  rw [quart,sqrt_div hx,sqrt_div (sqrt_nonneg _)]
  rfl
lemma quart_sq (x : ℝ) : quart x ^ 2 = √x := sq_sqrt (sqrt_nonneg _)
lemma quart_pow (hx : 0 ≤ x) : quart x ^ 4 = x := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,quart_sq,sq_sqrt hx]
@[simp] lemma quart_zero : quart 0 = 0 := by simp [quart]
@[simp] lemma quart_one : quart 1 = 1 := by simp [quart]
lemma quart_large (hx : 1 ≤ x) : 1 ≤ quart x := quart_one ▸ quart_mono hx
lemma quart_low (hx : x ≤ 1) : quart x ≤ 1 := (quart_mono hx).trans_eq quart_one
lemma quart_below (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x ≤ y^4) : quart x ≤ y :=
  le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hy (by rw [quart_pow hx]; exact he)
lemma pot_nn (a b : ℝ) : 0 ≤ pot a b := mul_nonneg (quart_nn _) (quart_nn _)
lemma pot_swap (a b : ℝ) : pot a b = pot b a := mul_comm _ _
lemma pot_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    pot (a*x) (b*y) = pot a b * pot x y := by
  rw [pot,quart_mul ha,quart_mul hb,pot,pot]
  ring
lemma pot_div (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℝ) :
    pot (x/a) (y/b) = pot x y / pot a b := by
  rw [pot,quart_div hx,quart_div hy,pot,pot]
  ring

lemma sqrt_tangent (hx : 0 ≤ x) : 2*√x ≤ 1+x := by
  nlinarith only [sq_sqrt hx,sq_nonneg (√x-1)]

lemma quart_tangent (hx : 0 ≤ x) : 4*quart x ≤ 3+x := by
  unfold quart
  linarith only [sqrt_tangent hx,sqrt_tangent (sqrt_nonneg x)]

lemma pot_tangent (hx : 0 ≤ x) (hy : 0 ≤ y) : 4*pot x y ≤ 2+x+y := by
  unfold pot
  linarith only [sq_nonneg (quart x-quart y),quart_sq x,quart_sq y,sqrt_tangent hx,sqrt_tangent hy]

lemma pot_strict (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 1 ≤ M) (hc : x ≤ M)
    (hh : h*(4*M) ≤ 1) (hh' : 0 ≤ h) :
    4*pot x y + h*(x-1)^2 ≤ 2+x+y := by
  have he : (√x+1)^2 ≤ 4*M := by nlinarith only [sq_sqrt hx,sqrt_tangent hx,hc,hm]
  have hs : (x-1)^2 = (√x+1)^2*(√x-1)^2 := by
    rw [← mul_pow,show (√x+1)*(√x-1)=x-1 by nlinarith only [sq_sqrt hx]]
  have hb : h*(x-1)^2 ≤ (√x-1)^2 := by
    rw [hs,← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _)
      ((mul_le_mul_of_nonneg_left he hh').trans hh)
  unfold pot
  linarith only [sq_nonneg (quart x-quart y),quart_sq x,quart_sq y,hb,sq_sqrt hx,sqrt_tangent hy]

end CZ
end FourTerm
