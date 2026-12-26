module

public import FourTermBound.DVSimultaneous

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
open Grid DI
variable {I : Box} {b t δ : ℝ} {V : Progressions I.n}


variable {α β : Type} {s u : Finset α} {M ε r : ℝ} {g : α → ℂ}

variable {Q : Rule α} {G : α → β → Pt I.n → ℂ} {U : β → Prop}

def level (b : ℝ) := exp (b^24)
def rate (b : ℝ) := exp (-(b^9000))

lemma rate_pos (b : ℝ) : 0 < rate b := exp_pos _
lemma level_pos (b : ℝ) : 0 < level b := exp_pos _

lemma sum_errors (hb : 100 ≤ b) {i j k : ℕ} (hi : k < i) (hj : k < j) :
    exp (-(b^i)) + exp (-(b^j)) ≤ exp (-(b^k)) := by
  have h : 1 ≤ b^k := one_le_pow₀ (by linarith only [hb])
  have hi' : exp (-(b^i)) ≤ exp (-1 - b^k) :=
    exp_monotone (by linarith only [power_step hb hi,h])
  have hj' : exp (-(b^j)) ≤ exp (-1 - b^k) :=
    exp_monotone (by linarith only [power_step hb hj,h])
  apply (add_le_add hi' hj').trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
    (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_monotone (by linarith only)

lemma pay (hb : 100 ≤ b) {i j k : ℕ} (hi : i < j) (hk : k < j) :
    exp (b^i)*exp (-(b^j)) ≤ exp (-(b^k)) := by
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hb hi,power_step hb hk,
    one_le_pow₀ (by linarith only [hb] : 1 ≤ b) (n:=j)]

lemma grid_bill (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) :
    exp ((6+18*I.n)*b^26)*exp (-(b^29)) + exp (-(b^26/100))*level b ≤ exp (-(b^4)) := by
  have h : 1 ≤ b := by linarith only [hb]
  have hl : (6+18*I.n)*b^26 ≤ b^28 := by
    have he : 6+18*I.n ≤ 100*b := by linarith only [hn,hb]
    apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ b^26)).trans
    rw [mul_assoc,← pow_succ']
    exact power_step hb (by decide)
  apply le_trans _ (sum_errors hb (by decide : 4 < 27) (by decide : 4 < 22))
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right (exp_monotone hl) (exp_pos _).le).trans
      (pay hb (by decide) (by decide))
  rw [level,← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 25 < 26),power_step hb (by decide : 24 < 25),
    pow_le_pow_right₀ h (by decide : 22 ≤ 24),one_le_pow₀ h (n:=24)]

theorem uniform_at_scale (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b)
    (hc : ∀ i ∈ Q.nodes, ∀ j, U j → ∀ z ∈ I.sites, ‖G i j z‖ ≤ level b)
    (h : ∀ W, Slice (b^32) I W →
      ∃ u, Controls (I:=I) Q U G W u ∧ Q.apply u ≤ exp (-(b^29))) :
    ∃ u, Q.apply u ≤ exp (-(b^4)) ∧ ∀ V, Slice b I V → Controls (I:=I) Q U G V u := by
  have h₁ : 1 ≤ b := by linarith only [hb]
  have hg := le_self_pow₀ h₁ (by decide : (26:ℕ) ≠ 0)
  obtain ⟨u,hu,hv⟩ := simultaneous (hb.trans hg) (hn.trans hg)
    (level_pos b).le (exp_pos _).le hc
    (fun W hw => h W (enlarge hw (pow_le_pow_right₀ h₁ (by decide))))
  refine ⟨u,hu.trans (grid_bill hb hn),fun V ht => hv V (enlarge ht ?_)⟩
  have hh := power_step hb (by decide : 1 < 26)
  rw [pow_one] at hh
  linarith only [hh]

end DP
end FourTerm
