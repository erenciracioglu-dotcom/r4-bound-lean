module

public import FourTermBound.DVDFMass
public import FourTermBound.DVDFEnergy

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DF.Fourier
variable {α β : Type} {s : Finset α} {Γ : Finset (α → ℂ)} {F G χ ψ : α → ℂ}
  {a b δ r L : ℝ}

open Grid Smoothing DQ
variable {I : Box} {m n q d : ℕ} {V : Progressions n}
  {x y v w : Pt n} {Z X Y : Pt n → ℂ}

variable {Λ : Finset (Pt n → ℂ)} {ε : ℝ}

variable {B : Finset (Pt n)}


lemma Gram.unscaled (h : Gram B Λ δ) (hc : covers Λ q) (hq : 0 < q) (x : Pt n)
    (hf : ∀ y ∈ B, ‖X y‖ ≤ 1) :
    relative B q x * ‖cavg (selected B q x) (residual B Λ X)‖ ≤
      (q:ℝ)^n*(Λ.card*δ) := by
  rw [← abs_of_nonneg (relative_nn B q x),← Real.norm_eq_abs,← Complex.norm_real,
    ← norm_mul,← normalize hq]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => (Λ.card:ℝ)*δ) ?_).trans
  · rw [sum_const,nsmul_eq_mul,cube_card,Nat.cast_pow]
  intro v hv
  rw [norm_mul,(tone_harmonic hq v).unit,one_mul]
  exact h.accuracy hf (hc _ hv)

lemma Gram.conditional (h : Gram B Λ δ) (hc : covers Λ q) (hq : 0 < q) (x : Pt n)
    (hf : ∀ y ∈ B, ‖X y‖ ≤ 1) (hh : (q:ℝ)^n*δ ≤ 1/2) :
    |avg (selected B q x) (fun y => (residual B Λ X y).re)| ≤
      2*(q:ℝ)^n*(Λ.card*δ) := by
  rw [← cavg.re]
  apply (Complex.abs_re_le_norm _).trans
  have hp : 1/2 ≤ relative B q x := by
    linarith only [hh,(abs_le.mp (h.relative_error hc hq x)).1]
  linarith only [mul_le_mul_of_nonneg_right hp
    (norm_nonneg (cavg (selected B q x) (residual B Λ X))),h.unscaled hc hq x hf]

end DF.Fourier
end FourTerm
