module

public import FourTermBound.DVEnergy
public import FourTermBound.DVLocalScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Fourier
open Grid
variable {α : Type} {d : ℕ} {B r : ℝ} {s : Finset α} {Z : α → Vec d}

def width (B : ℝ) := ⌈exp (10*B)⌉₊

lemma width_pos (B : ℝ) : 0 < width B := Nat.ceil_pos.mpr (exp_pos _)

lemma width_upper (hb : 100 ≤ B) (hd : (d:ℝ) ≤ B) :
    ((d*width B + 1:ℕ):ℝ) ≤ exp (12*B) := by
  have he : (width B:ℝ) ≤ exp (11*B) := by
    have h := Nat.ceil_lt_add_one (exp_pos (10*B)).le
    have hh : 1 ≤ exp (10*B) := one_le_exp_iff.mpr (by linarith only [hb])
    rw [show 11*B = B+10*B by ring,exp_add,width]
    linarith only [h,hh,mul_le_mul_of_nonneg_right
      (show 2 ≤ exp B by linarith only [hb,add_one_le_exp B]) (exp_pos (10*B)).le]
  rw [show 12*B = B+11*B by ring,exp_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  have h₁ : 1 ≤ exp (11*B) := one_le_exp_iff.mpr (by linarith only [hb])
  have h₂ : (d:ℝ)+1 ≤ exp B := by linarith only [hd,add_one_le_exp B]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (exp_pos (11*B)).le,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) d)]

lemma precision (hr : exp (-(2*B)) ≤ r) :
    1/(width B:ℝ) ≤ exp (-(8*B))*r := by
  apply le_trans (one_div_le_one_div_of_le (exp_pos _) (Nat.le_ceil (exp (10*B))))
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (exp_pos _).le)
  rw [one_div,← exp_neg,← exp_add]
  exact exp_monotone (by linarith only)

lemma mass_budget (hb : 100 ≤ B) (hd : (d:ℝ) ≤ B) (hd' : 0 < d) :
    exp (-(B^3)) + exp (-(B^3)) + (exp (-(8*B))^d)^2 ≤ 1/((d*width B+1:ℕ):ℝ)^d := by
  have hh : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  have h₁ : exp (-(B^3)) ≤ exp (-(16*B*d)) := by
    apply exp_monotone
    linarith only [power_step hb (by decide : 2 < 3),sq_nonneg B,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ B by linarith only [hb])]
  have h₂ : (exp (-(8*B))^d)^2 = exp (-(16*B*d)) := by
    rw [← exp_nat_mul,sq,← exp_add]
    congr 1
    ring
  have h₃ : 3*exp (-(16*B*d)) ≤ exp (-(d* (12*B))) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show 3 ≤ exp 2 by linarith only [add_one_le_exp 2]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    nlinarith only [hb,hh]
  apply le_trans _ (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (width_upper hb hd) d))
  rw [one_div,← exp_nat_mul (12*B) d,← exp_neg]
  linarith only [h₁,h₂,h₃]

/-- Finite localization by a 2d-th moment, allowing a simultaneous cutoff
on the rows and on the negative character average. -/
theorem detect (hs : s.Nonempty) (Z : α → Vec d) (hb : 100 ≤ B)
    (hd : (d:ℝ) ≤ B) (hr : exp (-(2*B)) ≤ r) :
    exp (-(B^3)) ≤ avg s (fun x => testZero (Z x) r) ∨
    ∃ b, smallRow b (exp (B^3)) ∧ avg s (fun x => (character b (Z x)).re) < -exp (-(B^3)) := by
  rcases Nat.eq_zero_or_pos d with hd'|hd'
  · subst d
    left
    apply le_trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ B^3)))
    rw [← avg.const hs 1]
    refine avg.mono fun x _ => ?_
    have h : closeZero (Z x) r := fun i => Fin.elim0 i
    simp only [testZero,ite_eq_left h,le_refl]
  by_cases h : ∀ b, smallRow b (exp (B^3)) →
      -exp (-(B^3)) ≤ avg s (fun x => (character b (Z x)).re)
  · left
    have hw : ((d*width B+1:ℕ):ℝ) ≤ exp (B^3) := by
      apply (width_upper hb hd).trans
      have hh := power_step hb (by decide : 1 < 3)
      rw [pow_one] at hh
      exact exp_monotone (by linarith only [hb,hh])
    have h₁ := energy_lower hs (width_pos B) (exp_pos _).le
      (Z:=Z) (fun b hn => h b (fun j => (hn j).trans hw))
    have h₂ := energy_upper hs (width_pos B) ((exp_pos _).trans_le hr) (precision hr) Z
    linarith only [h₁,h₂,mass_budget hb hd hd']
  · push Not at h
    exact Or.inr h

end Fourier
end FourTerm
