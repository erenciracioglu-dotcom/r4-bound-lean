module

public import FourTermBound.DVXShift
public import FourTermBound.DVDCMost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DX
open DG DG.Pairing DC
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- For most translations, a function times the translate of another one
has all Fourier coefficients small, when the product of the two cubes is
small. -/
theorem shift_most (C₀ : Pairing G) (B C : G → ℂ) {θ : ℝ} (hθ : 0 < θ) :
    Most (sqrt (C₀.cube B) * sqrt (C₀.cube C) / θ^4)
      (fun h => ∀ ξ, ‖C₀.coeff (fun x => B x * C (x+h)) ξ‖ ≤ θ) := by
  have hp : 0 < θ^4 := by positivity
  have hb (h : G) : bad (fun h => ∀ ξ, ‖C₀.coeff (fun x => B x * C (x+h)) ξ‖ ≤ θ) h ≤
      (∑ ξ, ‖C₀.coeff (fun x => B x * C (x+h)) ξ‖^4) * (θ^4)⁻¹ := by
    have hs : 0 ≤ ∑ ξ, ‖C₀.coeff (fun x => B x * C (x+h)) ξ‖^4 :=
      sum_nonneg fun ξ _ => by positivity
    by_cases hh : ∀ ξ, ‖C₀.coeff (fun x => B x * C (x+h)) ξ‖ ≤ θ
    · have e : bad (fun h => ∀ ξ, ‖C₀.coeff (fun x => B x * C (x+h)) ξ‖ ≤ θ) h = 0 :=
        ite_eq_left hh
      rw [e]
      exact mul_nonneg hs (inv_nonneg.mpr hp.le)
    · have e : bad (fun h => ∀ ξ, ‖C₀.coeff (fun x => B x * C (x+h)) ξ‖ ≤ θ) h = 1 :=
        ite_eq_right hh
      rw [e]
      push Not at hh
      obtain ⟨ξ,hξ⟩ := hh
      rw [← div_eq_mul_inv,le_div_iff₀ hp,one_mul]
      exact (pow_le_pow_left₀ hθ.le hξ.le 4).trans
        (single_le_sum (f:=fun ξ => ‖C₀.coeff (fun x => B x * C (x+h)) ξ‖^4)
          (fun _ _ => by positivity) (mem_univ ξ))
  unfold Most
  apply (av_mono hb).trans
  rw [av_right,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (shift_bound C₀ B C) hp.le

end DX
end FourTerm
