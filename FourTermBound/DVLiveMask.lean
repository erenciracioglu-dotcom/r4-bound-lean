module

public import FourTermBound.DVTicketRule
public import FourTermBound.DVMaskPrice
public import FourTermBound.DVBuiltSampler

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
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

variable {β : Type} [Fintype β]

namespace Presentation
variable {J : Presentation A γ (Tickets A β)}

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

open CoeffRow Cover

open Geometry
variable {s : Tickets A β} {h : Mono A.total × γ → ℤ}
  (hc : H.Columns)

variable {L' : A.Coeff}

variable (hd : H.Rows)

variable (F : Tickets A β → (Mono A.total × γ → ZMod q) →
    DQ.Random.Cube q A.a (rank p) (width p))
  (R : DQ.Random.Cube q A.a (rank p) (width p) → Prop)

variable (hm : ∀ L s h, G.Live L s h →
  A.mixedTable call q L = F s (Rule.negative q h))

include call H

lemma test_weight (s h) :
    (H.large.rule call J.D).testAt F R s h =
      J.weight s * ENNReal.ofReal (if R (F s (Rule.negative q h)) then (1:ℝ)/4 else 0) := by
  rw [Rule.testAt,Rule.priceAt,H.weights,← H.large.rule_weight call,
    ← ENNReal.ofReal_mul ((H.large.rule call J.D).charge_nn _)]
  split <;> ring_nf

include hm

lemma test_term (L : A.Coeff) (s h) :
    (H.large.rule call J.D).testAt F R s h *
      ENNReal.ofReal (Whole.entry J.M (axesInput (A:=A) J.D J.loc)
        (J.axes.coordsAt A.b L + J.X s) h) =
    G.term L s h * ENNReal.ofReal (if R (A.mixedTable call q L) then (1:ℝ)/4 else 0) := by
  rw [H.test_weight call F R,G.at_entry,mul_right_comm,← term]
  by_cases h0 : G.term L s h = 0
  · simp [h0]
  rw [hm L s h (G.term_live h0)]

include hc hd

lemma test_formula (L : A.Coeff) :
    ENNReal.ofReal (A.mask (H.sampler call hc hd).density
      (fun X => R (A.mixedTable call q X)) L) =
    Whole.marked J.M (axesInput (A:=A) J.D J.loc) J.X
      ((H.large.rule call J.D).testAt F R) (J.axes.coordsAt A.b L) := by
  rw [Whole.marked]
  simp_rw [H.test_term call F R hm,ENNReal.tsum_mul_right]
  rw [← G.sum_terms,← H.sampler_formula call hc hd L,Chart.mask]
  split
  · rw [← ENNReal.ofReal_mul (((H.sampler call hc hd).regular.cap L).1)]
    ring_nf
  simp

variable [NeZero q]

theorem mask_mean :
    DM.ShiftMean (A.mask (H.sampler call hc hd).density (fun X => R (A.mixedTable call q X)))
      (((H.large.rule call J.D).joint F).prob R/4) := by
  have hp := A.regular_mask (H.sampler call hc hd).regular
    (H.sampler call hc hd).chart (A.mixed_depends call q R)
  have hh := J.axes.mean_masked hp J.det (input_cont J) (input_nn J) (input_prob J)
    ((H.large.rule call J.D).mask_sum F R) (X:=J.X) (c:=A.b) (H.test_formula call hc hd F R hm)
  rw [(H.large.rule call J.D).mean_sum F R] at hh
  exact hh

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
