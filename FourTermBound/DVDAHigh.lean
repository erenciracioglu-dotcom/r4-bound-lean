module

public import FourTermBound.DVDAIntense
public import FourTermBound.DVDAEdges

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

lemma level_size (hf : ∀ x, ‖f x‖ ≤ 1) (ht : 0 < t) (hc : t ≤ C.cube f) :
    t/2 * Fintype.card G ≤ (level C f (t/2)).card := by
  apply (capture hf ht hc).trans
  exact (sum_le_sum (s:=level C f (t/2)) fun x _ => cap C hf x).trans_eq (by simp)

lemma total_lower (h : A ⊆ level C f r) : r * A.card ≤ ∑ y ∈ A, intensity C f y := by
  simpa only [sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ)] using
    sum_le_sum (s:=A) (fun _ hy => mem.mp (h hy))

theorem dense (hf : ∀ x, ‖f x‖ ≤ 1) (ht : 0 < t) (ha : A ⊆ level C f (t/2)) :
    t^2/8*(A.card:ℝ)^2 ≤ Walk.count A (level C f (t^2/8)) := by
  have hl := pow_le_pow_left₀ (by positivity) (total_lower ha) 2
  have hh := Walk.across A (level C f (t^2/8)) (intensity C f) (cap C hf)
    (show 0 ≤ t^2/8 by positivity) (fun _ hz => mem.mpr hz)
  linarith only [hl.trans ((pairs C hf A).trans hh)]

end DG.Derivatives
end FourTerm
