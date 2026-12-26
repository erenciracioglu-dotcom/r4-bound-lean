module

public import FourTermBound.DVXSquareBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG Cubes Cubes.Count

section group
variable {G : Type} [AddCommGroup G] [Fintype G] (C : Pairing G)

lemma coeff_conj (f : G → ℂ) (ξ : G) :
    C.coeff (fun x => conj (f x)) (-ξ) = conj (C.coeff f ξ) := by
  unfold Pairing.coeff
  rw [← cavg.star]
  refine cavg.congr fun x _ => ?_
  rw [chi_neg_left C,map_mul,Complex.conj_conj]

/-- The parallelogram sum with two conjugated corners is the sum of the fourth
powers of the Fourier coefficients. -/
theorem square_energy (f : G → ℂ) :
    square f (fun x => conj (f x)) (fun x => conj (f x)) f =
      (((Fintype.card G : ℝ)^3 * ∑ ξ, ‖C.coeff f ξ‖^4 : ℝ) : ℂ) := by
  rw [square_fourier C]
  push_cast
  congr 1
  refine sum_congr rfl fun ξ _ => ?_
  rw [coeff_conj C f ξ]
  have h : C.coeff f ξ * conj (C.coeff f ξ) = ((‖C.coeff f ξ‖ : ℝ) : ℂ)^2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  calc C.coeff f ξ * (C.coeff f ξ * conj (C.coeff f ξ) * conj (C.coeff f ξ))
      = (C.coeff f ξ * conj (C.coeff f ξ)) * (C.coeff f ξ * conj (C.coeff f ξ)) := by ring
    _ = ((‖C.coeff f ξ‖ : ℝ) : ℂ)^4 := by
        rw [h]
        ring

end group

/-- The fourth power of a sum over the box is at most the size of the padded
group times the parallelogram sum with two conjugated corners. -/
theorem box_fourth (I : Box) (f : Pt I.n → ℂ) :
    ‖∑ x ∈ I.sites, f x‖^4 ≤ (Fintype.card (Padded I) : ℝ) *
      (∑ t ∈ quads I.sites,
        f t.1 * conj (f t.2.1) * conj (f t.2.2) * f (t.2.1 + t.2.2 - t.1)).re := by
  have hN' : (Fintype.card (Padded I) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconj : lift I (fun x => conj (f x)) = fun u => conj (lift I f u) := by
    funext u
    unfold lift
    rw [map_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · rfl
    · rw [map_zero]
  have he := square_energy (pairing I) (lift I f)
  rw [← hconj,square_lift] at he
  have hc0 : (pairing I).coeff (lift I f) 0 =
      (∑ x ∈ I.sites, f x) / (Fintype.card (Padded I) : ℂ) := by
    rw [coeff_eq,lift_sum I f (fun u => conj ((pairing I).χ 0 u))]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [(pairing I).symm,(pairing I).zero,map_one,mul_one]
  have hsum : ∑ x ∈ I.sites, f x =
      (Fintype.card (Padded I) : ℂ) * (pairing I).coeff (lift I f) 0 := by
    rw [hc0,mul_div_assoc',mul_div_cancel_left₀ _ hN']
  have h0 : ‖(pairing I).coeff (lift I f) 0‖^4 ≤
      ∑ ξ, ‖(pairing I).coeff (lift I f) ξ‖^4 :=
    single_le_sum (f := fun ξ => ‖(pairing I).coeff (lift I f) ξ‖^4)
      (fun ξ _ => by positivity) (mem_univ 0)
  rw [he,Complex.ofReal_re,hsum,norm_mul,Complex.norm_natCast,mul_pow]
  calc (Fintype.card (Padded I) : ℝ)^4 * ‖(pairing I).coeff (lift I f) 0‖^4
      ≤ (Fintype.card (Padded I) : ℝ)^4 * ∑ ξ, ‖(pairing I).coeff (lift I f) ξ‖^4 :=
        mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = (Fintype.card (Padded I) : ℝ) *
        ((Fintype.card (Padded I) : ℝ)^3 * ∑ ξ, ‖(pairing I).coeff (lift I f) ξ‖^4) := by
        ring

end DX
end FourTerm
