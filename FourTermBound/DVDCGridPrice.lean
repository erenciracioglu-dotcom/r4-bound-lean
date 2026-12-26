module

public import FourTermBound.DVDCMost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
  {q : ℕ} {c b u v t L : ℝ} {f g : α → ℝ}

variable {W : α → ℝ} {R η ρ : ℝ} {P Q : α → Prop}


lemma grid_price (hq : 0 < q) (he : 0 ≤ η) :
    ((1+2*η)^q)^q * (1+η)^q + η ≤ (((1+2*η)^q)^2)^q := by
  let s := (1+2*η)^q
  have hs : 1 ≤ s := one_le_pow₀ (by linarith only [he])
  have hu : (1+η)^q + η ≤ s := by
    apply (absorb hq (le_add_of_nonneg_right he) he).trans_eq
    unfold s
    rw [show 1+η+η = 1+2*η by ring]
  have ht : 1 ≤ s^q := one_le_pow₀ hs
  change s^q * (1+η)^q + η ≤ (s^2)^q
  rw [sq,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hu.trans (le_self_pow₀ hs hq.ne')) (zero_le_one.trans ht))
  rw [mul_add]
  exact add_le_add_right (le_mul_of_one_le_left he ht) _

end DC
end FourTerm
