module

public import FourTermBound.DVCZScale

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize ShiftRoth.Pair.Optimize.Levels
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C U P : Finset G}

variable {n m : ℕ} {δ : ℝ}

def moment (A U : Finset G) (b : ℝ) (n : ℕ) :=
  ShiftRoth.avg U fun x => ShiftRoth.avg U fun y => corr A b (x-y)^n

theorem moment_refine (sc : Scale L a) (bigA : 10^450 ≤ a)
    (rk : rankOK Γ (a^12)) (reg : Reg Γ r) (thin : Thin Γ (a^12) r u)
    (ha : A.Nonempty) (hb : 0 < b) (hd : exp (-L) ≤ size A/b)
    (hu : U.Nonempty) (hs : U ⊆ ball Γ r)
    (hc : Paid (size (ball Γ (r+slack Γ*r))) (size U) L)
    (hn : 10000 ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 2000*L)
    (hm : (109/100)^n ≤ moment A U b n) :
    Improvement A b L Γ r (20000*log a) := by
  have hl := sc.large
  have hv := mul_le_mul_of_nonneg_left hm (mul_nonneg (size_nonneg U) (size_nonneg U))
  unfold moment at hv
  rw [← pair_avg hu hu] at hv
  obtain ⟨P,sub,card,energy_p⟩ := sift_self hu ha hb
    (u:=109/100) (by norm_num) (show (0:ℝ) ≤ 24/25 by norm_num) (high_sift_power hn) hv
  have price := seed_cost (size_nonneg _) hl hd hn' card
  have hp := size_pos.mp (price.pos (size_pos.mpr hu))
  exact energy_refine sc bigA rk reg thin ha hb hd hp (sub.trans hs)
    ((hc.trans price).relax (size_nonneg _) (by unfold Levels.budget; nlinarith only [hl]))
    (by linarith only [energy_p])

end CZ
end FourTerm
