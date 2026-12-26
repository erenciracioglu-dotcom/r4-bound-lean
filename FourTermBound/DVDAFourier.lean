module

public import FourTermBound.DVCorrelationTransform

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

def intensity (C : Pairing G) (f : G → ℂ) (x : G × G) :=
  ‖C.coeff (diff f x.1) x.2‖^2

def kernel (C : Pairing G) (x y : G × G) :=
  C.χ x.2 y.1 * conj (C.χ y.2 x.1)

omit [Fintype G] in
lemma kernel_sub (C : Pairing G) (x y z : G × G) :
    kernel C x (y-z) = kernel C x y * conj (kernel C x z) := by
  rw [kernel,kernel,kernel,Prod.fst_sub,Prod.snd_sub,C.sub,C.symm (y.2-z.2),
    C.sub,C.symm x.1 y.2,C.symm x.1 z.2]
  simp only [map_mul,starRingEnd_self_apply]
  ring

lemma as_corr (C : Pairing G) (f : G → ℂ) (h ξ : G) :
    (intensity C f (h,ξ):ℂ) = C.coeff (corr (diff f h) (diff f h)) ξ := by
  rw [C.transform_corr,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

lemma exchange (f : G → ℂ) (h k : G) :
    corr (diff f h) (diff f h) k = corr (diff f k) (diff f k) h := by
  apply cavg.congr
  intro a _
  simp only [diff,map_mul,starRingEnd_self_apply,add_right_comm a k h]
  ring

lemma partial_sum (C : Pairing G) (f : G → ℂ) (h k : G) :
    ∑ ξ, (intensity C f (h,ξ):ℂ) * C.χ ξ k = corr (diff f k) (diff f k) h := by
  simp only [as_corr]
  exact (C.invert _ k).trans (exchange f h k)

/-- The derivative intensities are fixed by the alternating Fourier transform. -/
theorem self (C : Pairing G) (f : G → ℂ) (y : G × G) :
    (∑ x, (intensity C f x:ℂ) * kernel C x y) =
      (Fintype.card G:ℂ) * (intensity C f y:ℂ) := by
  rcases y with ⟨k,η⟩
  rw [Fintype.sum_prod_type,as_corr]
  simp only [kernel,← mul_assoc,← sum_mul,partial_sum]
  rw [coeff,cavg,card_univ,Complex.ofReal_natCast,mul_div_cancel₀]
  exact_mod_cast Fintype.card_pos.ne'

end DG.Derivatives
end FourTerm
