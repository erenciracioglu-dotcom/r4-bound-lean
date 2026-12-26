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
namespace DG
variable {G : Type} [AddCommGroup G] [Fintype G]


namespace Pairing
variable (C : Pairing G) {f g : G → ℂ} {x y z : G}

variable {α β : Type} {s : Finset α} {t : Finset β} {ε : ℝ}

def modes (f : G → ℂ) (ε : ℝ) := univ.filter (fun ξ => ε ≤ ‖C.coeff f ξ‖)
def partialSum (f : G → ℂ) (ε : ℝ) (x : G) :=
  ∑ ξ ∈ C.modes f ε, C.coeff f ξ * C.χ ξ x

lemma clipped_coeff (f : G → ℂ) (ε : ℝ) (ξ : G) :
    C.coeff (f - C.partialSum f ε) ξ =
      if ξ ∈ C.modes f ε then 0 else C.coeff f ξ := by
  let z := fun y => if y ∈ C.modes f ε then C.coeff f y else 0
  have he : C.partialSum f ε = C.poly z := by
    ext x : 1
    simp only [partialSum,poly,z,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [he]
  have hl (g : G → ℂ) : C.coeff (f-g) ξ = C.coeff f ξ - C.coeff g ξ := by
    simp only [coeff,Pi.sub_apply,sub_mul,cavg.sub]
  rw [hl,C.recover]
  unfold z
  split <;> simp

lemma clipped_flat (f : G → ℂ) (hε : 0 ≤ ε) : C.Flat (f - C.partialSum f ε) ε := by
  intro ξ
  rw [C.clipped_coeff]
  split
  · rwa [norm_zero]
  next hn => exact le_of_not_ge fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma clipped_power (f : G → ℂ) (ε : ℝ) : power (f - C.partialSum f ε) ≤ power f := by
  rw [C.parseval,C.parseval f]
  apply sum_le_sum
  intro ξ _
  rw [C.clipped_coeff]
  split
  · simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact sq_nonneg _
  exact le_rfl

lemma count (hp : power f ≤ 1) (hε : 0 ≤ ε) :
    ((C.modes f ε).card:ℝ)*ε^2 ≤ 1 := by
  rw [← nsmul_eq_mul,← sum_const]
  rw [C.parseval] at hp
  apply le_trans _ hp
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (C.modes f ε)) (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro ξ hi
  exact pow_le_pow_left₀ hε (mem_filter.mp hi).2 _

lemma coeff_cap (hf : ∀ x, ‖f x‖ ≤ 1) (ξ : G) : ‖C.coeff f ξ‖ ≤ 1 := by
  apply cavg.norm_le univ_nonempty
  intro x _
  rw [norm_mul,RCLike.norm_conj,C.norm,mul_one]
  exact hf _

end Pairing
end DG
end FourTerm
