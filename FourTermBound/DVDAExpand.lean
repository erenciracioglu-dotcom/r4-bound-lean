module

public import FourTermBound.DVDABoxFourier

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

omit [Fintype H] in
lemma coeff_flip (u : G →+ H) (B : Finset G) (a : G → ℂ) (ξ : H) :
    coeff C (-u) B a ξ = ∑ x ∈ B, a x * C.χ ξ (u x) := by
  simp only [coeff,AddMonoidHom.neg_apply,C.neg,starRingEnd_self_apply]

omit [Fintype H] in
lemma joint (B E : Finset G) (u : G →+ H) (a b c : G → ℂ) (ξ : H) :
    coeff C u E c ξ * (coeff C (-u) B a ξ * coeff C (-u) B b ξ) =
      ∑ x ∈ B, ∑ y ∈ B, a x*b y*(coeff C u E c ξ*C.χ ξ (u (x+y))) := by
  rw [coeff_flip,coeff_flip,sum_mul,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [map_add,C.add]
  ring

lemma expand (hu : Set.InjOn u E) (he : ∀ x ∈ B, ∀ y ∈ B, x+y ∈ E) (a b c : G → ℂ) :
    (Fintype.card H:ℂ)*sumForm B a b c =
      ∑ ξ, coeff C u E c ξ * (coeff C (-u) B a ξ * coeff C (-u) B b ξ) := by
  simp only [joint]
  rw [sum_comm,sumForm,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [← mul_sum,invert C hu (he x hx y hy)]
  ring

lemma cross (hu : Set.InjOn u B) (ha : UnitOn B a) (hb : UnitOn B b) :
    ∑ ξ, ‖coeff C u B a ξ‖ * ‖coeff C u B b ξ‖ ≤ (Fintype.card H:ℝ)*B.card := by
  have ht (ξ : H) : ‖coeff C u B a ξ‖ * ‖coeff C u B b ξ‖ ≤
      (‖coeff C u B a ξ‖^2 + ‖coeff C u B b ξ‖^2)/2 := by
    linarith only [sq_nonneg (‖coeff C u B a ξ‖-‖coeff C u B b ξ‖)]
  apply (sum_le_sum (s:=univ) fun ξ _ => ht ξ).trans
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  rw [← div_eq_mul_inv]
  linarith only [energy C hu ha,energy C hu hb]

end DG.Skew
end FourTerm
