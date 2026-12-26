module

public import FourTermBound.DVFiniteTransform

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

def Flat (f : G → ℂ) (ε : ℝ) := ∀ ξ, ‖C.coeff f ξ‖ ≤ ε

def diff (f : G → ℂ) (h x : G) := f (x+h) * conj (f x)

def corr (f g : G → ℂ) (h : G) := cavg univ fun x => f (x+h) * conj (g x)

lemma translate (f : G → ℂ) (v : G) (ξ : G) :
    C.coeff (fun x => f (x+v)) ξ = C.coeff f ξ * C.χ ξ v := by
  rw [coeff,coeff,← cavg.mul_right]
  have he (x : G) : conj (C.χ ξ x) * C.χ ξ v = conj (C.χ ξ (x-v)) := by
    rw [C.sub,map_mul,starRingEnd_self_apply]
  simp only [mul_assoc,he,cavg]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight v) _ _ (fun x => by simp)

lemma transform_corr (f g : G → ℂ) (ξ : G) :
    C.coeff (corr f g) ξ = C.coeff f ξ * conj (C.coeff g ξ) := by
  conv_lhs => simp only [coeff,corr,← cavg.mul_right]
  rw [cavg.comm]
  conv_rhs => rhs; rw [coeff,← cavg.star]
  rw [← cavg.mul]
  apply cavg.congr
  intro x _
  simp only [map_mul,starRingEnd_self_apply]
  conv_lhs => simp only [mul_right_comm _ (conj (g x)),cavg.mul_right]
  have ht := C.translate f x ξ
  conv_lhs at ht => simp only [coeff,add_comm _ x]
  rw [ht]
  ring

lemma corr_bound (hf : C.Flat f ε) (g : G → ℂ) :
    power (corr f g) ≤ ε^2 * power g := by
  rw [C.parseval,C.parseval g,mul_sum]
  apply sum_le_sum
  intro ξ _
  rw [C.transform_corr,norm_mul,RCLike.norm_conj,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf ξ) 2) (sq_nonneg _)

lemma derivative (hf : C.Flat f ε) (ξ : G) :
    avg univ (fun h => ‖C.coeff (diff f h) ξ‖^2) ≤ ε^2 * power f := by
  let g := fun x => f x * C.χ ξ x
  have he (h : G) : C.coeff (diff f h) ξ = corr f g h := by
    simp only [coeff,corr,g,diff,map_mul,mul_assoc]
  have hp : power g = power f := by simp only [g,power,norm_mul,C.norm,mul_one]
  simp only [he]
  exact (C.corr_bound hf g).trans_eq (congrArg (fun t => ε^2 * t) hp)

lemma total_derivative (f : G → ℂ) :
    avg univ (fun h => power (diff f h)) = (power f)^2 := by
  simp only [power,diff,norm_mul,RCLike.norm_conj,mul_pow]
  rw [avg.commute]
  have he (x : G) : avg univ (fun h => ‖f (x+h)‖^2) = avg univ (fun h => ‖f h‖^2) := by
    unfold avg
    exact congrArg (fun t : ℝ => t/((univ : Finset G).card:ℝ))
      (Equiv.sum_comp (Equiv.addLeft x) (fun y => ‖f y‖^2))
  rw [sq,← avg.mul univ]
  apply avg.congr
  intro x _
  rw [avg.mul_right,he]

end Pairing
end DG
end FourTerm
