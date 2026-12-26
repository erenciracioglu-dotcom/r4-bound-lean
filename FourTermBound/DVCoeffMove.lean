module

public import FourTermBound.DVPaidChange
public import FourTermBound.DVCandidate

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

lemma wrapped (x : ℝ) : |FourTerm.residual x| ≤ 1/2 := by
  rw [FourTerm.residual,nearest,abs_le]
  constructor <;> linarith only [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

lemma error_move (hl : A.charted L) (hr : 0 ≤ r) (hm : DM.congruent 2 L L' r)
    (m : Mono A.total) (k) :
    |errorAt A L m k - errorAt A L' m k| ≤ 4*r := by
  rw [← mon_restore m,error_mon,error_mon]
  let s := m.val.1
  let t := m.val.2
  change |FourTerm.residual (A.entry L s t k) - FourTerm.residual (A.entry L' s t k)| ≤ _
  by_cases ht : r ≤ 1/4
  · have hh : close (A.entry L s t k) (A.entry L' s t k) r := by
      obtain ⟨a,ha⟩ := A.entry_near (q:=1) hr (by simpa using hm) s t k
      exact ⟨a,by simpa using ha⟩
    have hz : |FourTerm.residual (A.entry L s t k)| ≤ 1/8 := hl s t k
    exact (close_residual hh (by linarith only [ht,hz])).trans (by linarith only [hr])
  apply (abs_sub _ _).trans
  exact (add_le_add (wrapped _) (wrapped _)).trans (by linarith only [ht])

include call

lemma chart_rate : 4 / chartWidth (B p) w ≤ exp (8*P p) := by
  have hx : 1 ≤ budget p w := by linarith only [call.forecast.large,budget_ge p w]
  have ht : budget p w ≤ P p :=
    ((le_self_pow₀ hx (by decide : (200000:ℕ) ≠ 0)).trans call.late.dr).trans (base_time call)
  have hw : exp (-(budget p w)) ≤ w := by
    have hh := call.late.budget
    rw [one_div,log_inv] at hh
    rw [← le_log_iff_exp_le call.width]
    linarith only [hh,call.forecast.large]
  have hv : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
  rw [div_le_iff₀ hv,chartWidth]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw (exp_pos _).le) (exp_pos _).le)
  rw [← exp_add,← exp_add]
  linarith only [add_one_le_exp (8*P p+(-(4*B p)+ -budget p w)),ht,call.high_P,call.B_P]

lemma move_normalized (hl : A.charted L) (hr : 0 ≤ r) (hm : DM.congruent 2 L L' r)
    (m : Mono A.total) (k) :
    |errorAt A L m k / chartWidth (B p) w - errorAt A L' m k / chartWidth (B p) w| ≤
      exp (8*P p)*r := by
  have hv : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
  rw [← sub_div,abs_div,abs_of_pos hv]
  apply (div_le_div_of_nonneg_right (error_move hl hr hm m k) hv.le).trans
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (chart_rate call) hr

omit [Fintype β] in
include G in
lemma coords_near (hl : A.charted L) (hr : 0 ≤ r) (hm : DM.congruent 2 L L' r)
    (i : γ) (m : Mono A.total) :
    |residualCoords J L m i - residualCoords J L' m i| ≤ exp (10*P p)*r := by
  rw [residualCoords,residualCoords,G.coordinate,G.coordinate]
  apply (A.norm (J.loc i) _ _ _ (mul_nonneg (exp_pos _).le hr)
    (move_normalized call hl hr hm m)).trans
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_monotone (by
    linarith only [call.power_P (by decide : 10 ≤ 10^25),call.high_P])) hr

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
