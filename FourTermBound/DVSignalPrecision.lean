module

public import FourTermBound.DVPreserveRows
public import FourTermBound.DVDJInput

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable (D : DJ.Expansion F (b^2))

def cutoff (b : ℝ) := exp (-(b^14))


def decomposition (hb : 100 ≤ b) (hf : Data F b) : DJ.Expansion F (b^2) :=
  (Fejer.vertical (C:=100) le_rfl d k F _
    (by push_cast; nlinarith only [hb] : ((100:ℕ):ℝ) ≤ b^2)
    (hf.increase (le_self_pow₀ (by linarith only [hb]) (by decide)))).some

lemma error (hb : 100 ≤ b) (hr : exp (-(b^5)) ≤ r) :
    2*exp (-((b^2)^4)) + (D.rows.card:ℝ)*(2*cutoff b) < r/100 := by
  have hp : 1 ≤ b := by linarith only [hb]
  have he := le_self_pow₀ hp (by decide : (5:ℕ) ≠ 0)
  have hl : exp (-((b^2)^4)) ≤ exp (-(b^8)) := by rw [← pow_mul]
  have ha : (D.rows.card:ℝ) * cutoff b ≤ exp (-(b^8)) := by
    apply (mul_le_mul_of_nonneg_right D.count (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp,← pow_mul]
    norm_num
    linarith only [power_step hb (by decide : 12 < 14),
      pow_le_pow_right₀ hp (by decide : (8:ℕ) ≤ 12),pow_nonneg (zero_le_one.trans hp) 8]
  have hm : 400*exp (-(b^8)) < exp (-(b^5)) := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (show 400 < exp (4*b) by linarith only [hb,add_one_le_exp (4*b)]) (exp_pos _))
    rw [← exp_add,exp_le_exp]
    linarith only [he,hb,power_step hb (by decide : 5 < 8)]
  linarith only [hl,ha,hm,hr]

lemma lattice (p : Pt d) (q : Pt k) {H : AddSubgroup (Vec k)} {v : Vec k}
    (hv : v ∈ H) (F : Test d k) (x : Vec d) (z : Vec k) :
    equivalent F H (x,z) (x+asReal p,z+asReal q+F.G.cross x (asReal p)+v) := by
  refine ⟨v,hv,fun r => ?_⟩
  have he := F.invariant x (z+(r+v)) p q
  change F.F x (z+(r+v)) = F.F (x+asReal p) (z+asReal q+F.G.cross x (asReal p)+v+r)
  exact he.symm.trans (congrArg _ (by abel))

end Signal
end FourTerm
