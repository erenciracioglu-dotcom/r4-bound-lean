module

public import FourTermBound.DVCZSchedule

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

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ} {J : Step G}

open ShiftRoth.Pair.Optimize.Levels

namespace Scheme
variable {S : Scheme} {i j : ℕ}

lemma rank_stop (hj : (j:ℝ) ≤ S.L) (hd : S.L^3 ≤ d) :
    exp S.v ≤ S.amount j d := by
  apply exp_monotone
  linarith only [mul_le_mul_of_nonneg_left hj S.rate,S.absorbed,
    mul_le_mul_of_nonneg_left hd S.rank]

lemma amount_low (hj : (j:ℝ) ≤ S.L) (hd : 0 ≤ d) :
    exp (-9*S.u) ≤ S.amount j d := by
  apply exp_monotone
  linarith only [mul_le_mul_of_nonneg_left hj S.rate,S.tiny,S.low,S.mild,
    mul_nonneg S.rank hd]

lemma amount_step (S : Scheme) (j : ℕ) (d : ℝ) :
    (1-S.ρ)*S.amount j d ≤ S.amount (j+1) d := by
  have he : 1-S.ρ ≤ exp (-S.γ) := by
    linarith only [S.safe,add_one_le_exp (-S.γ)]
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [amount,← exp_add]
  push_cast
  exact exp_monotone (by linarith only)

lemma budget_low (hj : (j:ℝ) ≤ S.L) (hd : 0 ≤ d) :
    exp (-9*S.u) ≤ (1-S.ρ)*S.amount j d := by
  have hh : exp (-1) ≤ 1-S.ρ := by
    rw [exp_neg,← one_div]
    apply le_trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
      (by linarith only [add_one_le_exp 1] : (2:ℝ) ≤ exp 1))
    linarith only [S.span.tiny]
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
  rw [← exp_add]
  apply exp_monotone
  linarith only [mul_le_mul_of_nonneg_left hj S.rate,S.tiny,S.low,S.mild,
    mul_nonneg S.rank hd]

omit [Fintype G] in
lemma rank_fee (S : Scheme) (j : ℕ) (Γ Λ : Finset (CharG G)) :
    S.amount j (size (Γ ∪ Λ)) ≤ S.amount j (size Γ) * exp (S.σ*size Λ) := by
  have he : size (Γ ∪ Λ) ≤ size Γ + size Λ := by
    unfold size
    exact_mod_cast card_union_le Γ Λ
  rw [amount,amount,← exp_add]
  exact exp_monotone (by linarith only [mul_le_mul_of_nonneg_left he S.rank])

lemma stage.reach (h : S.stage Γ R i) (hi : (i:ℝ) ≤ S.L) : Reach S.a S.L R :=
  h.2.relax h.1.pos.le
    (by linarith only [mul_le_mul_of_nonneg_right hi S.span.scale.log_nn])

lemma stage.continue (h : S.stage Γ R i)
    (hc : Cell (Γ ∪ Λ) r S.L S.H S.ρ) (hp : Paid R r (30000*log S.a)) :
    S.stage (Γ ∪ Λ) r (i+1) :=
  ⟨hc,(h.2.trans hp).relax hc.pos.le (by push_cast; linarith only)⟩

def level (h : S.stage Γ R i) (j : ℕ) (hf : ∀ z, 0 ≤ f z) : Step G where
  parent := ball Γ R
  f := f
  old := S.base i
  next := S.base (i+1)
  amount := S.amount j (size Γ)
  limit := S.κ
  fee := S.σ
  save := S.ρ
  present := ball_ne _ h.1.pos.le
  nn := hf
  positive := (S.old_pos _).le
  drop := S.descend _
  budget := (exp_pos _).le
  base := S.nonneg
  pays := S.rank
  cheap := S.cheap
  saves := S.span.pos
  small := S.span.tiny
end Scheme

end CZ
end FourTerm
