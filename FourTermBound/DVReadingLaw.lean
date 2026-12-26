module

public import FourTermBound.DVIntegratedRead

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
variable {a₀ : Axis A → ℤ} {x₀ : Pt I.n} {m₀' : Pt A.a}

open Geometry
variable (hc : H.Columns) (hd : H.Rows) (ha : H.Aligned)

variable (V : Reader I.n d q (b^20000)) (a' : Axis A → ℤ)

open Segment
variable (S : Segment A b) (R : Drawn A) (s : Pt A.longs) (u : Pt A.small.n) (v : Pt A.large.n)

variable (h : RealSize p A.a) (Z : S.Smooth R (b^1800)) (W : DQ.Branch (S.raw R))
  {Y₁ Y₂ : Vec I.n} {y₁ y₂ : Vec A.a} {s₁ : ℝ}

variable {Q : ℕ} (h₁ : q ∣ Q) (h₂ : modulusOf S R W ∣ Q)
variable (he : b^60000 ≤ E p) (hu : u ∈ S.smallPart.support) (hv : v ∈ S.large.support)

variable (hm : q ∣ cover p w) (hq : 0 < q) (hl : (q:ℝ) ≤ exp (b^20000))
open DM.Joint

open CX
variable (Y₀ : Vec I.n) (x₁ : Pt I.n) (m₁ : Pt A.a)

def inBranch (Y : Vec I.n) :=
  avg (DQ.cube I.n (cover p w)) fun x => avg (DQ.cube A.a (cover p w)) fun m =>
    if W.agree x m u v then H.meanRead V S R u v Y x m else 0

def full (Y : Vec I.n) :=
  avg (S.raw R).inputs.support fun z =>
    H.meanRead V S R u v Y ((S.raw R).site z u v) ((S.raw R).output z u v)

def partialRead (Y : Vec I.n) :=
  Z.table.Q.apply fun t =>
    (Z.table.branch t).mass * H.inBranch V S R u v (Z.table.branch t) Y

lemma full_cap : |H.full V S R u v Y₀| ≤ 1 :=
  avg.abs_le (S.raw R).inputs.present fun _ _ => H.meanRead_cap V S R u v _ _ _

lemma full_cont : Continuous (H.full V S R u v) := by
  unfold full avg
  apply Continuous.div_const
  exact continuous_finsetSum _ fun _ _ => H.meanRead_cont V S R u v _ _

lemma inBranch_cap : |H.inBranch V S R u v W Y₀| ≤ 1 := by
  apply avg.abs_le (DQ.cube_nonempty _ (cover_pos p w))
  intro x _
  apply avg.abs_le (DQ.cube_nonempty _ (cover_pos p w))
  intro m _
  split
  · exact H.meanRead_cap V S R u v _ _ _
  simp

lemma inBranch_cont : Continuous (H.inBranch V S R u v W) := by
  unfold inBranch avg
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  apply Continuous.div_const
  apply continuous_finsetSum
  intro m _
  by_cases hg : W.agree x m u v
  · simp only [ite_eq_left hg]
    exact H.meanRead_cont V S R u v x m
  simp only [ite_eq_right hg]
  exact continuous_const

lemma partial_formula :
    H.partialRead V S R u v Z Y₀ = avg (DQ.cube I.n (cover p w)) fun x =>
      avg (DQ.cube A.a (cover p w)) fun m => H.meanRead V S R u v Y₀ x m *
        Z.table.Q.apply fun t => (Z.table.branch t).mask x m u v := by
  simp only [partialRead,inBranch,← avg.mul]
  rw [Rule.avg_comm]
  apply avg.congr
  intro x _
  rw [Rule.avg_comm]
  apply avg.congr
  intro m _
  rw [← Rule.mul]
  apply Rule.congr
  intro t _
  rw [DQ.Branch.mask]
  split <;> ring

include hm in
theorem cover_close :
    |H.partialRead V S R u v Z Y₀ - H.full V S R u v Y₀| ≤ exp (-((b^1800)^24)) := by
  have hi := (S.raw R).load_mean (H.meanRead_period V S R u v hm Y₀) u v
  rw [partial_formula,full,← hi,show (S.raw R).M = cover p w from rfl,← avg.sub]
  apply avg.abs_le (DQ.cube_nonempty _ (cover_pos p w))
  intro x _
  rw [← avg.sub]
  apply avg.abs_le (DQ.cube_nonempty _ (cover_pos p w))
  intro m _
  rw [mul_comm ((S.raw R).load _ _ _ _),← mul_sub,abs_mul,abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (H.meanRead_cap V S R u v _ _ _)).trans
    (Z.table.close _ _ _ _)
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
