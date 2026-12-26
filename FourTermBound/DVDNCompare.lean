module

public import FourTermBound.DVSheetWidth
public import FourTermBound.DVDNSpatialUniform
public import FourTermBound.DVDNMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

/-- The parts of DN §3's comparison at one prime used by the
rank tests. The comparison on the mixed rectangle is to the
independent discrete bumps and uniform deck entries, before
approximating the former by uniform residues. -/
def Compare (call : Call p C δ w t I f U) (Q : Rule (Drawn A)) :=
  ∀ (q : ℕ) [Fact q.Prime], q ≤ modulusLimit (budget p w) →
    (∀ R : DQ.Random.Table q I.n (width p) → Prop, Q.prob (fun L => R (A.residue q L.R.inputs)) ≤
      (A.prior call).prob (fun u => R (A.residue q u)) + exp (-(P p^7))) ∧
    ∃ W : Rule (DQ.Random.Cube q A.a (rank p) (width p)), Sheet.Independent (T p) W ∧
      ∀ R : DQ.Random.Cube q A.a (rank p) (width p) → Prop, Q.prob (fun L => R (DQ.Random.mixed L.raw q (A.near (free_bounds call).1) A.far)) ≤
        W.prob R + exp (-(P p^7))

lemma precision (call : Call p C δ w t I f U) :
    exp (-(P p^7)) ≤ 1/(2*(T p:ℝ)) := by
  rw [exp_neg,one_div]
  apply inv_anti₀ (mul_pos (by norm_num) (time_pos _))
  rw [← time_eq]
  apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have hp := power_step (by linarith only [call.high_P] : 100 ≤ P p) (by decide : 1 < 7)
  rw [pow_one] at hp
  linarith only [hp,call.high_P]

lemma Compare.trials (call : Call p C δ w t I f U) {Q : Rule (Drawn A)} (h : Compare call Q) :
    Trials call Q := by
  intro q inst hq
  have ht : q ≤ T p :=
    hq.trans ((Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _).trans call.late.upper)
  obtain ⟨hs,W,hw,he⟩ := h q hq
  have ha : 1/(2*(T p:ℝ)) + 1/(2*(T p:ℝ)) = 1/(T p:ℝ) := by ring
  constructor
  · intro R
    apply (hs R).trans
    apply (add_le_add (A.spatial_uniform call ht R) (precision call)).trans
    rw [add_assoc,ha]
  · intro R
    apply (he R).trans
    have hh := (Sheet.comparisons hw ht R).trans (add_le_add le_rfl (Sheet.total_cost A call))
    apply (add_le_add hh (precision call)).trans
    rw [add_assoc,ha]

end DN
end FourTerm
