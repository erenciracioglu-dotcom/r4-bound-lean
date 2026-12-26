module

public import FourTermBound.DVSheetMovement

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

def gate (G : J.Geometry (Sheets A β)) (L : A.Coeff) :=
  if validDigits G L then (1:ℝ) else 0

include H in
lemma fixed_iff (L : A.Coeff) :
    validDigits G L ↔
      ∀ m i, G.digitAt L m (.inr i) = Sum.elim (fun _ => 0) (fun i => actualInput A i m) i := by
  rw [validDigits,H.draws]
  constructor
  · intro he m i
    exact (congrFun (congrFun he m) (.inr i)).symm
  intro he
  funext m a
  cases a with
  | inl => rfl
  | inr i => exact (he m i).symm

include call

lemma small_digit (i : Fin A.o ⊕ Axis A) : H.digitScale (.inr i) ≤ exp (1000*P p) := by
  have ht : (T p:ℝ)^1000 = exp (1000*P p) := by rw [← time_eq,← exp_nat_mul];norm_num
  rcases i with i|i|i
  · exact (A.omitted i).2.trans (exp_monotone (by linarith only [call.B_P,call.high_P]))
  · exact (A.large.limit i).trans_eq ht
  exact (A.small.limit i).trans_eq ht

include hd

lemma gate_pair (hl : A.charted L) (hr : 0 ≤ r) (hm : DM.congruent 2 L L' r) :
    PairBound (P p^4) r (gate G L) (gate G L') := by
  have hh (Z) : |gate G Z| ≤ exp (P p^3) := by
    apply le_trans _ (one_le_exp (pow_nonneg (by linarith only [call.high_P] : 0 ≤ P p) 3))
    rw [gate];split <;> norm_num
  apply jump_bound call hr (hh _) (hh _)
  intro hne
  by_contra hn
  have he (m) (i : Fin A.o ⊕ Axis A) :
      G.digitAt L m (.inr i) = G.digitAt L' m (.inr i) := by
    by_contra hi
    exact hn (jump_cost call hr ((H.small_digit call i).trans
      (exp_monotone (by linarith only [call.high_P]))) hi (H.digit_move call hd hl hr hm _ _))
  apply hne
  simp only [gate,H.fixed_iff,he]

lemma paid_change (hl : A.charted L) (hr : 0 ≤ r) (hm : DM.congruent 2 L L' r) (i : β) :
    PairBound (P p^4) r
      (scaledPaid (A:=A) J.D (H.large.loc i) (H.large.size i) (ticket G L i))
      (scaledPaid (A:=A) J.D (H.large.loc i) (H.large.size i) (ticket G L' i)) :=
  paid_pair call (H.large.loc i) (H.large.lower i) hr fun m =>
    H.digit_move call hd hl hr hm (.inl i) m

omit hd [Fintype β] in
include G in
lemma real_change (hl : A.charted L) (hr : 0 ≤ r) (hm : DM.congruent 2 L L' r) (i : γ) :
    PairBound (P p^4) r (atRow J (residualCoords J L) i) (atRow J (residualCoords J L') i) :=
  (allRow (A:=A) J.D (J.loc i)).real_input_pair call (axis_short J.D (J.loc i))
    (A.parameters.dim call) hr (x:=fun m => residualCoords J L m i)
    (y:=fun m => residualCoords J L' m i) (coords_near call (G:=G) hl hr hm i)

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
