module

public import FourTermBound.DVDNWeightedProbability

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

namespace LiftLaw
variable (H : LiftLaw A) (call : Call p C δ w t I f U)

/-- The comparison integral of the lift-sheet law on a single
cover. The factor four compensates the mask normalization. -/
def Mixed : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≤ modulusLimit (budget p w) →
    ∃ W : Rule (DQ.Random.Cube q A.a (rank p) (width p)),
      Sheet.Independent (T p) W ∧
      ∀ R : DQ.Random.Cube q A.a (rank p) (width p) → Prop,
        DM.ShiftMean (A.mask H.density (fun X => R (A.mixedTable call q X))) (W.prob R/4)

lemma mixed_match {L : Drawn A} (hL : L ∈ (H.law call).nodes) (q : ℕ) :
    DQ.Random.mixed L.raw q (A.near (free_bounds call).1) A.far =
      A.mixedTable call q (A.coefficients call L.R.inputs) := by
  obtain ⟨u,rfl⟩ := (H.decode call).realized hL
  rfl

theorem compare (hh : H.Mixed call) : Compare call (H.law call) := by
  intro q hq hq'
  have ht : q ≤ T p :=
    hq'.trans ((Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _).trans call.late.upper)
  have hpos : 0 < q := hq.out.pos
  obtain ⟨W,hW,h⟩ := hh q hq'
  refine ⟨?_,W,hW,?_⟩
  · intro R
    linarith only [(abs_le.mp (H.spatial_event call hpos ht R)).2]
  intro R
  have hv : |W.prob R| ≤ 1 := by rw [abs_of_nonneg (W.prob_nn R)]; exact W.prob_le R
  have he := H.lift_event call hpos ht (A.mixed_depends call q R) hv (h R)
  let G (L : Drawn A) := R (A.mixedTable call q (A.coefficients call L.R.inputs))
  have hm : (H.law call).prob (fun L =>
      R (DQ.Random.mixed L.raw q (A.near (free_bounds call).1) A.far)) ≤ (H.law call).prob G := by
    apply Rule.prob_mono
    intro L hL hl
    exact (congrArg R (H.mixed_match call hL q)).mp hl
  apply hm.trans
  change |(H.law call).prob G - W.prob R| ≤ _ at he
  linarith only [(abs_le.mp he).2]

theorem rank_bound (hh : H.Mixed call) :
    (H.law call).prob (fun L => ¬ L.Good) ≤ exp (-((p:ℝ)^2)) :=
  rank_estimate call ((H.compare call hh).trials call)

lemma mean_formula (g : Pt I.n → ℝ) :
    (H.law call).apply (mean g) =
      (A.prior call).apply (fun u => avg A.box.sites (g ∘ A.place u) *
        H.density (A.coefficients call u)) / H.normalizer call :=
  H.spatial call (fun u => avg A.box.sites (g ∘ A.place u))

end LiftLaw
end DN
end FourTerm
