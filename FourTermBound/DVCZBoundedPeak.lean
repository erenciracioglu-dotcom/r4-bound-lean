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

lemma exp_slight {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) : exp x ≤ 1+2*x := by
  have he := add_one_le_exp (-x)
  rw [exp_neg] at he
  have hh : 1 ≤ (1+2*x) * (exp x)⁻¹ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (show 0 ≤ 1+2*x by positivity))
    nlinarith only [mul_le_mul_of_nonneg_left hx' hx]
  rwa [← div_eq_mul_inv,one_le_div (exp_pos _)] at hh

namespace Step
variable {J : Step G}
namespace Match
variable {T : Match J}

lemma peak_limit (T : Match J) (ha : J.Calm A) (x : G)
    (hd : J.ratio A ≤ 10^5 * localD T.inner A x)
    (hx : 0 < localD T.inner A x) (hv : J.Choice V d)
    (hl : Lifted (piece T.inner A x) V (size T.inner) r T.m)
    (hr : 2*(J.limit*d) ≤ r/(100*T.m)) :
    exp (J.limit*d) ≤ 10^8 := by
  obtain ⟨y,hy⟩ := hl.highest
  have hu := (exp_monotone hr).trans (hy.trans ((div_le_iff₀ hx).mpr (T.cap ha x hd hv y)))
  rw [two_mul,exp_add] at hu
  exact le_of_mul_le_mul_right hu (exp_pos _)

lemma peak_cap (T : Match J) (ha : J.Calm A) (x : G)
    (hd : J.ratio A ≤ 10^5 * localD T.inner A x)
    (hx : 0 < localD T.inner A x) (hv : J.Choice V d)
    (hp : exp (J.limit*d) ≤ 10^8) (y : G) :
    localD V (piece T.inner A x) y / localD T.inner A x ≤ 10^16 := by
  apply (div_le_iff₀ hx).mpr
  apply (T.cap ha x hd hv y).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [hp]) hx.le

lemma fee_cost (T : Match J) (hd : 0 ≤ d)
    (hp : exp (J.limit*d) ≤ 10^8) : exp (J.fee*d) ≤ 1+J.save := by
  have he := (add_one_le_exp _).trans hp
  have hs : 2*(J.fee*d) ≤ J.save := by
    linarith only [mul_le_mul_of_nonneg_right T.light hd,
      mul_le_mul_of_nonneg_left he J.saves.le,J.saves]
  exact (exp_slight (mul_nonneg J.pays hd) (by linarith only [hs,J.small])).trans
    (by linarith only [hs])

lemma improved_cost (T : Match J) (ha : J.Calm A)
    (hc : C.Nonempty)
    (hx : 0 < localD T.inner A x) (hd : J.ratio A ≤ 10^5*localD T.inner A x)
    (hs : T.Improved (piece T.inner A x)) :
    ∃ V d, J.Active T.inner T.larger T.law T.q V d ∧
      exp (J.fee*d) ≤ 1+J.save ∧
      ReturnedCost T.larger V (piece T.inner A x) C (size T.inner)
        (1 - 1/(10^18:ℝ)*(1/(400*T.m))/4) := by
  obtain ⟨V,d,r,h,hg,hr⟩ := hs
  have hp := peak_limit T ha x hd hx h.choice hg hr
  refine ⟨V,d,h,T.fee_cost h.choice.ok hp,?_⟩
  have hh : (piece T.inner A x).Nonempty :=
    size_pos.mp (lt_of_not_ge (fun hn =>
      (not_le.mpr hx) (div_nonpos_of_nonpos_of_nonneg hn T.live.le)))
  exact cost_strict (h.cover.sub (piece_sub _ _ _)) h.choice.live hh hc T.live
    T.bigger hg (by norm_num : (1:ℝ) ≤ 10^16) (T.peak_cap ha x hd hx h.choice hp)
    (by norm_num) (by norm_num) T.variance
end Match
end Step

end CZ
end FourTerm
