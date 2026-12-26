module

public import FourTermBound.DVDASkew

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Skew
variable {G : Type} [AddCommGroup G] {A B D : Finset G} {a b c : G → ℂ}
  {x y w z : G} {L t : ℝ}

variable {H : Type} [AddCommGroup H] [Fintype H] {u : G →+ H}
  {E : Finset G} (C : Pairing H)

def coeff (u : G →+ H) (E : Finset G) (c : G → ℂ) (ξ : H) :=
  ∑ z ∈ E, c z * conj (C.χ ξ (u z))

lemma invert (hu : Set.InjOn u E) (hx : x ∈ E) (c : G → ℂ) :
    (∑ ξ, coeff C u E c ξ * C.χ ξ (u x)) = (Fintype.card H:ℂ)*c x := by
  have he (z) : ∑ ξ, c z*conj (C.χ ξ (u z)) * C.χ ξ (u x) =
      c z * (if u x-u z = 0 then (Fintype.card H:ℂ) else 0) := by
    rw [← C.orthogonal,mul_sum]
    apply sum_congr rfl
    intro ξ _
    rw [C.symm (u x-u z),C.sub]
    ring
  simp only [coeff,sum_mul]
  rw [sum_comm]
  simp only [he]
  rw [sum_eq_single_of_mem x hx,sub_self,ite_eq_left rfl,mul_comm]
  intro z hz hn
  rw [ite_eq_right (sub_ne_zero.mpr (fun ht => hn (hu hx hz ht).symm)),mul_zero]

lemma energy_identity (hu : Set.InjOn u B) (a : G → ℂ) :
    ∑ ξ, ‖coeff C u B a ξ‖^2 = (Fintype.card H:ℝ) * ∑ x ∈ B, ‖a x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  have he (ξ : H) : conj (coeff C u B a ξ) =
      ∑ x ∈ B, C.χ ξ (u x)*conj (a x) := by
    simp only [coeff,map_sum,map_mul,starRingEnd_self_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [he,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp only [← mul_assoc,← sum_mul,invert C hu hx]

lemma energy (hu : Set.InjOn u B) (ha : UnitOn B a) :
    ∑ ξ, ‖coeff C u B a ξ‖^2 ≤ (Fintype.card H:ℝ)*B.card := by
  rw [energy_identity C hu]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (sum_le_sum (s:=B) fun x hx => (show ‖a x‖^2 ≤ 1 from
    pow_le_one₀ (norm_nonneg _) (ha x hx))).trans_eq (by simp)

end DG.Skew
end FourTerm
