module

public import FourTermBound.DVVisible

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open DK
variable {d D : ℕ} {I : Box} {U : Fiber I d} {r : Pt d}
variable {R L T η : ℝ} {m : Fin I.n → ℕ}
variable {b k : ℝ}

lemma visible_cost (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b)
    (hD : (D:ℝ) ≤ exp b) (hk : b^4 ≤ k) :
    (4*exp (4*b))^(I.n^2) ≤ exp k ∧
    (D:ℝ)*(2*exp (b^2))^2*exp (4*b)^3 ≤ exp k := by
  have hp : 0 < b := by linarith only [hb]
  have he : 4 ≤ exp b := by linarith only [hb, add_one_le_exp b]
  have h₂ : 100*b ≤ b^2 := by nlinarith only [hb]
  constructor
  · apply le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right he (exp_pos _).le) _)
    rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_pow]
    have hg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
      (show 0 ≤ b + 4*b by positivity)
    linarith only [hg,hk,power_step hb (by decide : 3 < 4),pow_pos hp 3]
  · apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hD
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (show 2 ≤ exp b by linarith only [he]) (exp_pos (b^2)).le) 2) (by positivity)
        (exp_pos _).le) (by positivity))
    rw [← exp_add,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
    norm_num only [Nat.cast_ofNat]
    linarith only [hk,h₂,hp,power_step hb (by decide : 2 < 4)]

theorem visible_at_scale (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b)
    (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hk : b^4 ≤ k) (hi : I.Long k)
    (h : Ranked U (exp k)) (hr : smallRow r (exp k))
    (hz : ∃ z, U.W.mem z ∧ rowValue r z ≠ 0) :
    ∃ (i j : Fin I.n) (M N : ℕ), 0 < M ∧ 0 < N ∧
      (M:ℝ)*exp (b^2) ≤ I.H i ∧ (N:ℝ)*exp (b^2) ≤ I.H j ∧
      ∀ α β : ℕ → ℂ, (∀ y, ‖α y‖ ≤ 1) → (∀ z, ‖β z‖ ≤ 1) →
        ‖cavg (range M) (fun y => cavg (range N)
          (rectangle (mixed U r i j / D) α β y))‖ ≤ exp (-b)/2 := by
  have hp : 0 < b := by linarith only [hb]
  have h₂ : 100*b ≤ b^2 := by nlinarith only [hb]
  have h' : 2 ≤ exp (b^2) := by linarith only [hb,h₂,add_one_le_exp (b^2)]
  have hu (i : Fin I.n) : exp (b^2)^3 ≤ (I.H i:ℝ) := by
    rw [← exp_nat_mul,← le_log_iff_exp_le (by exact_mod_cast I.pos i)]
    norm_num only [Nat.cast_ofNat]
    linarith only [hk,hi i,power_step hb (by decide : 2 < 4),sq_nonneg b]
  choose m hm hm' hl hl' using fun i => many_shifts h' (hu i)
  have hc (i) : exp (4*b)^3 ≤ (m i:ℝ) := by
    apply le_trans _ (hm' i)
    rw [← exp_nat_mul,exp_le_exp]
    norm_num only [Nat.cast_ofNat]
    linarith only [h₂,hp]
  have ha (i) : (I.H i:ℝ) ≤ 2 * exp (b^2) * m i := by
    rw [mul_right_comm]
    exact hl' i
  obtain ⟨h₁,h₃⟩ := visible_cost hb hn hd hk
  obtain ⟨hl₁,_,hl₂⟩ := exp_inputs hb
  obtain ⟨i,j,hij⟩ := visible hD (by linarith only [hl₁]) (by positivity)
    hc ha h₁ h₃ (exp_pos _) hl₂ h hr hz
  exact ⟨i,j,m i,m j,hm i,hm j,hl i,hl j,hij⟩

end DM
end FourTerm
