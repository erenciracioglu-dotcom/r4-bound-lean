module

public import FourTermBound.DVCZTuning
public import FourTermBound.DVCZRates
public import FourTermBound.DVCZCut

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

def instanceOf (h : Batch t v L m k) (hp : 4*toll L (√L) ≤ p) : Scheme where
  a := √L
  L := L
  H := width L
  ρ := discount m
  m := m
  k := k
  n := depth (height L m)
  t := t
  u := height L m
  v := v
  p := p
  κ := limit m L
  σ := fee m L
  γ := shrink m
  span := h.span
  tune := h.tune
  low := h.input
  mild := h.hv
  up := h.up
  room := h.time
  price := hp
  spend := h.spend
  nonneg := h.base
  rank := h.rank
  rate := h.positive
  cheap := h.cheap
  light := h.light
  peak := h.peak
  safe := h.safe
  finish := h.finish
  tiny := h.tiny
  absorbed := h.absorbed

theorem priced (hp : 4*toll L (√L) ≤ p)
    (hf : DC.Capped f (exp v)) (hc : DC.Compared p b (4*exp (-p)) f) (hb : b ≤ 1+t/2) :
    DC.CutAt (1+100*t) v f := (h.instanceOf hp).bound hf hc hb

lemma factor_pos : 1 ≤ factor m := by
  unfold factor
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.one_m)

lemma sqrt_bound : log (√L) ≤ 4 * factor m * log (2*v) := by
  have hp : 0 < factor m := by linarith only [h.factor_pos]
  have hv : 0 < v := by linarith only [h.input]
  have hd : 1/2 ≤ log (2*v) := log_two_low.trans (log_le_log (by norm_num)
    (by linarith only [h.input]))
  have he : log v ≤ log (2*v) := log_le_log hv (by linarith only [h.input])
  have hl : log (√L) ≤ log L := by
    apply log_le_log (sqrt_pos_of_pos h.lp)
    have he := mul_le_mul_of_nonneg_left (show 1 ≤ L by linarith only [h.huge]) h.lp.le
    exact sqrt_le_iff.mpr ⟨h.lp.le,by linarith only [he]⟩
  apply hl.trans
  rw [h.cost,log_mul hp.ne' hv.ne']
  linarith only [log_le_sub_one_of_pos hp,he,mul_le_mul_of_nonneg_left hd hp.le,
    le_mul_of_one_le_left (show 0 ≤ log (2*v) by linarith only [hd]) h.factor_pos,hp]

lemma fee_ceiling (hA : 10^8*(factor m)^5 ≤ a) :
    4*toll L (√L) ≤ a*v^4*log (2*v) := by
  have hv : 0 ≤ v := by linarith only [h.input]
  have hh : 0 ≤ log (2*v) := log_nonneg (by linarith only [h.input])
  have he := mul_le_mul_of_nonneg_left h.sqrt_bound (pow_nonneg h.lp.le 4)
  rw [toll]
  have hp : 0 ≤ factor m := by linarith only [h.factor_pos]
  rw [h.cost,mul_pow] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right hA (mul_nonneg (pow_nonneg hv 4) hh),
    mul_nonneg (pow_nonneg hp 5) (mul_nonneg (pow_nonneg hv 4) hh)]
end Batch

end CZ
end FourTerm
