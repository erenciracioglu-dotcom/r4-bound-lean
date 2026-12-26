module

public import FourTermBound.DVDAFourier

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

def signal (C : Pairing G) (A : Finset (G × G)) (x : G × G) :=
  ∑ y ∈ A, kernel C x y

lemma first_complex (C : Pairing G) (f : G → ℂ) (A : Finset (G × G)) :
    (∑ x, (intensity C f x:ℂ)*signal C A x) =
      (Fintype.card G:ℂ) * ∑ y ∈ A, (intensity C f y:ℂ) := by
  simp only [signal,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => self C f y

lemma first (C : Pairing G) (f : G → ℂ) (A : Finset (G × G)) :
    (∑ x, intensity C f x*(signal C A x).re) =
      (Fintype.card G:ℝ) * ∑ y ∈ A, intensity C f y := by
  have h := congrArg Complex.re (first_complex C f A)
  simp only [← Complex.ofReal_natCast,Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re] at h
  exact h

omit [Fintype G] in
lemma signal_sq (C : Pairing G) (A : Finset (G × G)) (x : G × G) :
    (‖signal C A x‖^2:ℝ) = (∑ y ∈ A, ∑ z ∈ A, kernel C x (y-z)).re := by
  simp only [kernel_sub,← mul_sum,← sum_mul,← map_sum,signal,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_re]

lemma second (C : Pairing G) (f : G → ℂ) (A : Finset (G × G)) :
    (∑ x, intensity C f x * ‖signal C A x‖^2) =
      (Fintype.card G:ℝ) * ∑ y ∈ A, ∑ z ∈ A, intensity C f (y-z) := by
  have h (y z : G × G) : (∑ x, intensity C f x * (kernel C x (y-z)).re) =
      (Fintype.card G:ℝ)*intensity C f (y-z) := by
    have h := congrArg Complex.re (self C f (y-z))
    simp only [← Complex.ofReal_natCast,Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re] at h
    exact h
  simp only [signal_sq,Complex.re_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  exact sum_congr rfl fun z _ => h y z

end DG.Derivatives
end FourTerm
