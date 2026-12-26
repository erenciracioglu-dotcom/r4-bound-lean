module

public import FourTermBound.DVCZChild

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

lemma quart_loss {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (ha : 0 < a)
    (hs : x + y = a) : quart x + y/a/4 * quart a ≤ quart a := by
  have h := quart_tangent (div_nonneg hx ha.le)
  rw [quart_div hx] at h
  have hu : x/a+y/a=1 := by rw [← add_div,hs,div_self ha.ne']
  have hv : quart x/quart a ≤ 1-y/a/4 := by linarith only [h,hu]
  linarith only [(div_le_iff₀ (quart_pos ha)).mp hv]

lemma high_cost (hσ : 4*σ ≤ κ) (hd : 0 ≤ d)
    (hk : 0 ≤ κ) (hm : 1000*exp (κ*d) ≤ M) :
    exp (σ*d)*quart M ≤ M/16 := by
  have hh := one_le_exp (mul_nonneg hk hd)
  have hM : 1000 ≤ M := by linarith only [hh,hm]
  have hM' : 0 ≤ M := by linarith
  have h : exp (σ*d) ≤ quart M := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (quart_nn M)
    rw [quart_pow hM',← exp_nat_mul]
    push_cast
    rw [← mul_assoc]
    exact (exp_monotone (mul_le_mul_of_nonneg_right hσ hd)).trans (by linarith)
  apply (mul_le_mul_of_nonneg_right h (quart_nn M)).trans
  rw [← sq,quart_sq]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [sq_sqrt hM']
  nlinarith only [mul_le_mul_of_nonneg_right hM hM',hM']

omit [Fintype G] in
lemma weight_loss (ha : A.Nonempty) (hb : 0 < b) (hv : V.Nonempty)
    (x : G) (C : Finset G) :
    weight (rest V A x) C b +
    (size V/b)*(localD V A x/density A b)/4 * weight A C b ≤ weight A C b := by
  have h₁ := density_nn (rest V A x) hb.le
  have h₂ := density_nn (piece V A x) hb.le
  have hs : density (rest V A x) b + density (piece V A x) b = density A b := by
    rw [density,density,density,← add_div,peel_size]
  have he : size V/b*(localD V A x/density A b) =
      density (piece V A x) b/density A b := by
    unfold localD density
    have hp := size_pos.mpr hv
    field_simp
  rw [he,weight,weight,pot,pot,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (quart_loss h₁ h₂ (density_pos ha hb) hs) (quart_nn _)

omit [Fintype G] in
lemma weight_ratio (ha : A.Nonempty) (hb : 0 < b) (x : G) (V C : Finset G) :
    pot (localD V A x) (density C b) =
      quart (localD V A x/density A b) * weight A C b := by
  have hp := quart_pos (density_pos ha hb)
  rw [weight,pot,pot,quart_div (local_nn _ _ _),← mul_assoc,div_mul_cancel₀ _ hp.ne']

omit [Fintype G] in
lemma Child.peel_mean (hc : Covers P C V) (hv : V.Nonempty) (hp : b ≤ size P)
    (ha : A.Nonempty) (hC : C.Nonempty) (hb : 0 < b) (he : 0 ≤ E)
    (h : Child V f β E) (z x : G) :
    av P (fun y => node (piece V A x) (piece V C y) (size V) (moved (test f β z) (x+y))) ≤
    E * (quart (localD V A x/density A b) * weight A C b) := by
  apply le_trans (avg_mono (s:=P) (fun y _ => h.pieces A C z (x+y) x y))
  rw [mul_avg,← weight_ratio ha hb]
  apply mul_le_mul_of_nonneg_left _ he
  simp only [weight,pot,localD,mul_avg]
  apply mul_le_mul_of_nonneg_left _ (quart_nn _)
  exact avg_quart (size_pos.mp (hb.trans_le hp)) (fun i _ => local_nn _ _ i) (density_pos hC hb)
    ((avg_local hc hv).le.trans (density_anti _ hb hp))

end CZ
end FourTerm
