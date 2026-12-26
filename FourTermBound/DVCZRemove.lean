module

public import FourTermBound.DVCZPeelCost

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

lemma peel_arith {X Y Z v p : ℝ} (he : 0 ≤ E) (hθ : 1/2 ≤ θ)
    (hv : 0 ≤ v) (_hp : 0 ≤ p) (hp' : p ≤ 2)
    (hY : 0 ≤ Y) (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hg : Z ≤ M/16)
    (h : X + v*M/4 * Y ≤ Y) :
    θ*E*X + v*p*(E*Z*Y) ≤ θ*E*Y := by
  have hh : p*Z ≤ θ*(M/4) := by
    apply (mul_le_mul hp' hg hZ (by norm_num)).trans
    linarith only [mul_le_mul_of_nonneg_right hθ hM]
  have hu := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (mul_nonneg hv he) hY)
  linarith only [hu,mul_le_mul_of_nonneg_left h
    (mul_nonneg (show 0 ≤ θ by linarith) he)]

omit [Fintype G] in
lemma remove (hc : Covers P C V) (hv : V.Nonempty) (hp : b ≤ size P)
    (hp' : size P/b ≤ 2) (ha : A.Nonempty) (hC : C.Nonempty)
    (hb : 0 < b) (he : 0 ≤ E) (hθ : 1/2 ≤ θ)
    (hσ : 4*σ ≤ κ) (hd : 0 ≤ d) (hk : 0 ≤ κ)
    (h : Child V f β (E*exp (σ*d)))
    (hm : 1000*exp (κ*d) ≤ localD V A x/density A b)
    (hr : node (rest V A x) C b (test f β z) ≤ θ*E*weight (rest V A x) C b) :
    node A C b (test f β z) ≤ θ*E*weight A C b := by
  have hv' := div_nonneg (size_nonneg V) hb.le
  have hp₀ := div_nonneg (size_nonneg P) hb.le
  rw [peel hc hv (size_pos.mp (hb.trans_le hp)) A x]
  apply le_trans (add_le_add hr
    (mul_le_mul_of_nonneg_left (h.peel_mean hc hv hp ha hC hb (by positivity) z x)
      (mul_nonneg hv' hp₀)))
  have h' := high_cost hσ hd hk hm
  have hh := peel_arith he hθ hv' hp₀ hp' (weight_nn A C b)
    (div_nonneg (local_nn _ _ _) (density_nn A hb.le))
    (mul_nonneg (exp_pos _).le (quart_nn _)) h' (weight_loss ha hb hv x C)
  convert hh using 1
  ring

end CZ
end FourTerm
