module

public import FourTermBound.DVDCPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

variable {x y z : Residue J} {a b : ℕ} {μ : Residue J → ℝ}

variable {H L : ℝ}

open DI DI.Cover
variable {D : ℕ} {g : Residue J → ℝ}

open Grid
variable {u v U φ : Residue J → ℝ} {χ : Residue J → ℂ} {p R A : ℝ}

variable {w : ℝ}

lemma fmt_cost (hD : 100 ≤ D) (t : ℝ) :
    fmt D (complexity t) 8 1 ≤ localCost D t := by
  have hw := complexity_lower t
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  rw [fmt,localCost,pow_one,mul_pow]
  have hl : log (2*complexity t) ≤ (2+complexity t)^2 := by
    nlinarith only [log_le_sub_one_of_pos (show 0 < 2*complexity t by positivity),
      sq_nonneg (complexity t),hw]
  calc
    _ ≤ (D:ℝ)*(2+complexity t)^8*(2+complexity t)^2 := by
      have hp : 0 ≤ log (2*complexity t) := by linarith only [log_half hw]
      gcongr; linarith only
    _ = (D:ℝ)*(2+complexity t)^10 := by ring
    _ ≤ _ := mul_le_mul (le_self_pow₀ hd (by decide))
      (pow_le_pow_right₀ (by linarith only [hw]) (show 10 ≤ 225 by decide))
      (by positivity) (by positivity)

def fee (A H t : ℝ) := price A (depth H (DC.length t))

structure Enough (D : ℕ) (A H t : ℝ) : Prop where
  price_low : 10 ≤ fee A H t
  power : depth H (DC.length t)^2 ≤ fee A H t
  length : DC.length t ≤ fee A H t
  horizontal : 2*fee A H t+1 ≤ fmt D (complexity t) 120 18
  central : 0 ≤ fmt D (complexity t) 8 1
  cost : 4*fee A H t ≤ localCost D t

theorem enough (hh : 2 ≤ H) (hA : 4 ≤ A) (hD : 100 ≤ D) (hd : charge A H ≤ D)
    (t : ℝ) : Enough D A H t := by
  have hv : 2*DC.length t ≤ depth H (DC.length t) := depth_cap hh (length_large t)
  have hs : depth H (DC.length t)^2 ≤ fee A H t := price_square hh (length_large t) hA
  have hu : 10 ≤ fee A H t := by
    nlinarith only [hs,hv,length_large t,sq_nonneg (depth H (DC.length t)-4)]
  have he : DC.length t ≤ fee A H t := by
    nlinarith only [hs,hv,length_large t,sq_nonneg (depth H (DC.length t)-1)]
  have hb : 4*fee A H t ≤ fmt D (complexity t) 8 1 := price_fmt hh (complexity_lower t) hA hd
  exact ⟨hu,hs,he,(show 2*fee A H t+1 ≤ 4*fee A H t by linarith only [hu]).trans
      (hb.trans (fmt_order D (complexity_lower t))),
    le_trans (by linarith only [hu]) hb,hb.trans (fmt_cost hD t)⟩

end DC
end FourTerm
