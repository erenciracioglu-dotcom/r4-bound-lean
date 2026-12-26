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

def smooth (s : Finset α) (v : α → G) (f : G → ℂ) (x : G) :=
  cavg s fun i => f (x+v i)

def weight (s : Finset α) (v : α → G) (ξ : G) :=
  ‖cavg s (fun i => C.χ ξ (v i))‖^2

lemma coeff_smooth (s : Finset α) (v : α → G) (f : G → ℂ) (ξ : G) :
    C.coeff (smooth s v f) ξ = C.coeff f ξ * cavg s (fun i => C.χ ξ (v i)) := by
  conv_lhs => simp only [coeff,smooth,← cavg.mul_right]
  rw [cavg.comm,← cavg.mul]
  apply cavg.congr
  intro i _
  exact C.translate f (v i) ξ

lemma power_smooth (s : Finset α) (v : α → G) (f : G → ℂ) :
    power (smooth s v f) = ∑ ξ, ‖C.coeff f ξ‖^2 * C.weight s v ξ := by
  rw [C.parseval]
  simp only [C.coeff_smooth,norm_mul,mul_pow,weight]

omit [Fintype G] in
lemma differences (s : Finset α) (v : α → G) (ξ : G) :
    C.weight s v ξ = avg s (fun i => avg s fun j => (C.χ ξ (v i - v j)).re) := by
  simp only [weight,cavg.square,C.sub]

end Pairing
end DG
end FourTerm
