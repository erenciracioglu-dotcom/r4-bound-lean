module

public import FourTermBound.DVModelPrice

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

lemma first_moment {v : α → ℝ} (he : 0 < ε)
    (h : Q.apply (fun i => v i^2) ≤ ε^2) :
    Q.apply (fun i => |v i|) ≤ ε := by
  have hc : Q.apply (fun _ => ε^2) ≤ ε^2 := Q.cap (sq_nonneg _) (fun _ _ => le_rfl)
  apply le_of_mul_le_mul_left _ (show 0 < 2*ε by positivity)
  rw [← Rule.mul]
  have hh (i) (_ : i ∈ Q.nodes) : 2*ε*|v i| ≤ v i^2 + ε^2 := by
    linarith only [sq_nonneg (|v i|-ε),sq_abs (v i)]
  apply (Q.mono hh).trans
  rw [Rule.add]
  linarith only [h,hc]

lemma second_bill (hb : 100 ≤ b) :
    exp (-(b^32)) + exp ((b^32)^60)*(rate b)^2 ≤ exp (-(b^30))^2 := by
  have hn : 1 ≤ b := by linarith only [hb]
  have hu : rate b ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hc : exp ((b^32)^60)*(rate b)^2 ≤ exp (-(b^32)) := by
    rw [sq]
    apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (rate_pos b).le hu)
      (exp_pos _).le).trans
    rw [← pow_mul,rate]
    exact pay hb (by decide) (by decide)
  apply (add_le_add_right hc _).trans
  apply (sum_errors hb (by decide : 31 < 32) (by decide : 31 < 32)).trans
  rw [sq,← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 30 < 31),one_le_pow₀ hn (n:=30)]

lemma earn (hb : 100 ≤ b) :
    level b * exp (-(b^30)) ≤ exp (-(b^29)) :=
  pay hb (by decide : 24 < 30) (by decide)

end DP
end FourTerm
