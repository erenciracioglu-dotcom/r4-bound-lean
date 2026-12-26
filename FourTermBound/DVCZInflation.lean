module

public import FourTermBound.DVCZPlan

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

lemma square_inflate (h : 0 ≤ ρ) (ht : ρ ≤ 1/10000) :
    (1+ρ)^2 ≤ 1+4*ρ := by
  nlinarith only [h,mul_le_mul_of_nonneg_left ht h]

lemma cube_inflate (h : 0 ≤ ρ) (ht : ρ ≤ 1/10000) :
    (1+ρ)^3 ≤ 1+4*ρ := by
  have h₂ := mul_le_mul_of_nonneg_left ht h
  linarith only [h,h₂,mul_le_mul_of_nonneg_left h₂ h]

lemma fee_inflate (h : 0 ≤ ρ) (ht : ρ ≤ 1/10000)
    (_hq : 0 ≤ q) (hp : 0 ≤ p) (he : 0 ≤ E)
    (hq' : q ≤ 1+ρ) (hp' : p ≤ 1+ρ) (he' : E ≤ 1+ρ) :
    q*p*E ≤ 1+4*ρ := by
  apply le_trans _ (cube_inflate h ht)
  rw [pow_succ,sq]
  exact mul_le_mul (mul_le_mul hq' hp' hp (by positivity)) he' he (by positivity)

lemma strict_discount (h : 0 ≤ ρ) (_ht : ρ ≤ 1/10000)
    (hq : q ≤ 1+4*ρ) (hw : 0 ≤ w) (hw' : w ≤ 1-100*ρ) :
    q*w ≤ 1-60*ρ := by
  apply (mul_le_mul hq hw' hw (by positivity)).trans
  nlinarith only [h,sq_nonneg ρ]

lemma outer_discount (h : 0 ≤ ρ) (ht : ρ ≤ 1/10000)
    (hp : 0 ≤ p) (hp' : p ≤ 1+ρ) (hq : 1-3*ρ ≤ q) :
    p^2 * (1-25*ρ) ≤ q*(1-ρ) := by
  have hu := (pow_le_pow_left₀ hp hp' 2).trans (square_inflate h ht)
  apply le_trans (mul_le_mul_of_nonneg_right hu (show 0 ≤ 1-25*ρ by linarith only [ht]))
  apply le_trans _ (mul_le_mul_of_nonneg_right hq (show 0 ≤ 1-ρ by linarith only [ht]))
  nlinarith only [h,sq_nonneg ρ]

lemma local_discount {x y : ℝ} (h : 0 ≤ ρ) (hy : 0 ≤ y) (hx : x ≤ y/2) :
    (1+4*ρ)*x ≤ (1-60*ρ)*x + 35*ρ*y := by
  nlinarith only [mul_le_mul_of_nonneg_left hx h,mul_nonneg h hy]

end CZ
end FourTerm
