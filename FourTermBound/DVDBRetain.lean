module

public import FourTermBound.DVDBLower

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ ShiftRoth DC Grid
open scoped ComplexConjugate
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p v t ε : ℝ}
variable {A C U P Z : Finset G} {m n : ℕ}
variable {x y h : G}
variable {φ : Vec m → ℝ} {γ : G → Vec m} {χ : CharG G} {T f g : G → ℝ}

lemma reserve (he : 0 ≤ ε) (hs : ε ≤ 1/4) :
    ref ε * exp (ε/100) ≤ exp (-(ε/100)) * (1+ε)^2 := by
  have hh : 1+ε/4 ≤ exp (-(ε/50)) * (1+ε) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (add_one_le_exp (-(ε/50))) (by positivity : 0 ≤ 1+ε))
    linarith only [he,mul_le_mul_of_nonneg_left hs he]
  unfold ref slack
  rw [show 100*(ε/400)=ε/4 by ring]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (show 0 ≤ 1+ε by positivity)) (exp_pos _).le).trans
  rw [show exp (-(ε/50))*(1+ε)*(1+ε)*exp (ε/100) =
      exp (-(ε/50))*exp (ε/100)*(1+ε)^2 by ring,
    ← exp_add,show -(ε/50)+ε/100= -(ε/100) by ring]

lemma retain (he : 0 ≤ ε) (hs : ε ≤ 1/4) {X Y j : ℝ}
    (hx : 0 ≤ X) (hj : 0 ≤ j)
    (hl : exp (-(ε/100))*X ≤ Y) (hu : Y ≤ exp (ε/100)*X) :
    exp (-(ε/100))*((j-(1+ε)^2)*X) ≤ (j-ref ε)*Y := by
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ ref ε by unfold ref slack; positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right (reserve he hs) hx,mul_le_mul_of_nonneg_left hl hj]

lemma retained (he : 0 ≤ ε) (hs : ε ≤ 1/4) (hp : 1 ≤ p) (hf : ∀ x, 0 ≤ f x)
    (ht : Torus p T) (ht' : exp (-p) ≤ av (fun x => (f x-(1+ε)^2)*f (x+h)*T x))
    (hg : ∀ x, exp (-(ε/100))*T x ≤ g x ∧ g x ≤ exp (ε/100)*T x) :
    exp (-2*p) ≤ av (fun x => diff f ε h x*g x) := by
  have hh := mul_le_mul_of_nonneg_left ht' (exp_pos (-(ε/100))).le
  rw [← exp_add,← av_mul] at hh
  apply le_trans ((exp_monotone (show -2*p ≤ -(ε/100)+ -p by linarith only [hp,hs])).trans hh)
  apply av_mono
  intro x
  unfold diff
  linarith only [mul_le_mul_of_nonneg_right
    (retain he hs (ht.cap.1 x) (hf x) (hg x).1 (hg x).2) (hf (x+h))]
end DB
end FourTerm
