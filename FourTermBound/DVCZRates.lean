module

public import FourTermBound.DVCZBatch
public import FourTermBound.DVCZVarianceFee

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
variable {d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ} {J : Step G}

open ShiftRoth.Pair.Optimize.Levels

namespace Batch
variable (h : Batch t v L m k)
include h

lemma safe : shrink m ≤ discount m := by
  apply div_le_self h.span.pos.le
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.one_m)

lemma base : 0 ≤ limit m L := by
  have := h.real_m
  have := h.lp
  unfold limit
  positivity

lemma positive : 0 ≤ shrink m := by
  have := h.span.pos
  have := h.real_m
  unfold shrink
  positivity

lemma rank : 0 ≤ fee m L := div_nonneg h.positive (sq_nonneg _)

lemma link : 10^10*fee m L = discount m * limit m L := by
  have := h.real_m
  have := h.lp
  unfold fee shrink limit
  field_simp

lemma cheap : 4*fee m L ≤ limit m L := by
  linarith only [h.link,h.rank,h.base,mul_le_mul_of_nonneg_right h.span.tiny h.base]

lemma light : 10^9*fee m L ≤ discount m*limit m L := by
  linarith only [h.link,h.rank]

lemma peak : 2*limit m L*(m*Levels.increment L) ≤ 1/(100*m) := by
  have := h.real_m
  have := h.lp
  unfold limit Levels.increment
  field_simp
  norm_num

lemma finish : 10*v ≤ shrink m*L := by
  have := h.real_m
  have hp := h.input
  rw [h.cost,factor,shrink,discount]
  field_simp
  linarith only [hp]

lemma tiny : shrink m*L ≤ height L m := by
  apply le_trans (mul_le_mul_of_nonneg_right (h.safe.trans h.span.small_fee) h.lp.le)
  rw [div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_left h.lp.le (by have := h.real_m; positivity)
    (by linarith only [h.real_m])

lemma absorbed : shrink m * L ≤ fee m L * L^3 := by
  have := h.lp
  unfold fee
  field_simp
  linarith only
end Batch

end CZ
end FourTerm
