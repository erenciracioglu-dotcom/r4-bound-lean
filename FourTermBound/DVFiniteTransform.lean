module

public import FourTermBound.DVFinitePairing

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

def coeff (f : G → ℂ) (ξ : G) := cavg univ fun x => f x * conj (C.χ ξ x)
def poly (a : G → ℂ) (x : G) := ∑ ξ, a ξ * C.χ ξ x
def power (f : G → ℂ) := avg univ fun x => ‖f x‖^2

omit [Fintype G] in
lemma interchange {α β : Type} (s : Finset α) (t : Finset β) (u : α → β → ℂ) :
    cavg t (fun j => ∑ i ∈ s, u i j) = ∑ i ∈ s, cavg t (u i) := by
  simp only [cavg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

lemma invert (f : G → ℂ) (x : G) : C.poly (C.coeff f) x = f x := by
  simp only [poly,coeff,← cavg.mul_right]
  rw [← interchange]
  have he (y : G) : (∑ ξ, f y * conj (C.χ ξ y) * C.χ ξ x) =
      if x = y then f y * (Fintype.card G:ℂ) else 0 := by
    have ha (ξ : G) : conj (C.χ ξ y) * C.χ ξ x = C.χ (x-y) ξ := by
      rw [mul_comm,← C.sub,C.symm]
    simp only [mul_assoc,ha,← mul_sum,C.orthogonal,sub_eq_zero,mul_ite,mul_zero]
  simp only [he,cavg,sum_ite_eq,mem_univ,ite_true,card_univ,Complex.ofReal_natCast]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast (Fintype.card_pos (α:=G)).ne')

lemma recover (a : G → ℂ) (ξ : G) : C.coeff (C.poly a) ξ = a ξ := by
  simp only [coeff,poly,sum_mul,mul_assoc]
  rw [interchange]
  simp only [cavg.mul,C.mean_orthogonal,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,ite_true]

lemma pairing (a f : G → ℂ) :
    cavg univ (fun x => C.poly a x * conj (f x)) = ∑ ξ, a ξ * conj (C.coeff f ξ) := by
  simp only [poly,sum_mul,mul_assoc]
  rw [interchange]
  apply sum_congr rfl
  intro ξ _
  rw [cavg.mul,coeff,← cavg.star]
  simp only [map_mul,starRingEnd_self_apply,mul_comm (C.χ ξ _)]

lemma parseval (f : G → ℂ) : power f = ∑ ξ, ‖C.coeff f ξ‖^2 := by
  have h := C.pairing (C.coeff f) f
  simp only [C.invert,Complex.mul_conj,Complex.normSq_eq_norm_sq,cavg.cast,
    ← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

lemma power_poly (a : G → ℂ) : power (C.poly a) = ∑ ξ, ‖a ξ‖^2 := by
  simp only [C.parseval (C.poly a),C.recover]

end Pairing
end DG
end FourTerm
