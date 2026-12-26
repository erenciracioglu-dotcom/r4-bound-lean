module

public import FourTermBound.DVBranchIntegral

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

lemma sum_error {α : Type} (Q : Rule α) {m g k : α → ℝ} {L ε : ℝ} (hm : ∀ i, 0 ≤ m i)
    (hl : Q.apply m ≤ L) (he : 0 ≤ ε) (hh : ∀ i, |g i-k i| ≤ ε) :
    |Q.apply (fun i => m i*g i) - Q.apply (fun i => m i*k i)| ≤ L*ε := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hl he)
  rw [← Rule.sub,Rule.apply,Rule.apply,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg (Q.pos i hi),abs_of_nonneg (hm i),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh i) (hm i)) (Q.pos i hi)

def layered :=
  Z.table.Q.apply fun t => (Z.table.branch t).mass *
    avg I.sites (branchSite V S R u v h Z (Z.table.branch t))

def contribution (x : Pt I.n) :=
  (Segment.base A x * (Z.spatial (FourTerm.normalized I x) * S.realMass R h x) /
    A.μ * readerAt A V x) * (Segment.price A x u v * Z.gate x u v)

lemma layered_eq :
    layered V S R u v h Z = avg I.sites (contribution V S R u v h Z) := by
  unfold layered
  simp_rw [← avg.mul]
  rw [Rule.avg_comm]
  apply avg.congr
  intro x _
  rw [contribution,Segment.Smooth.gate,← Rule.mul,← Rule.mul]
  apply Rule.congr
  intro t _
  rw [branchSite,DQ.Branch.mask]
  split <;> ring

lemma contribution_eq :
    (avg S.smallPart.support fun u => avg S.large.support fun v =>
      contribution V S R u v h Z x₁) = Z.value h x₁ * readerAt A V x₁ := by
  unfold contribution
  simp_rw [avg.mul]
  rw [Segment.Smooth.value,Segment.Smooth.labels]
  ring

lemma total_layers :
    (avg S.smallPart.support fun u => avg S.large.support fun v =>
      layered V S R u v h Z) = avg I.sites (fun x => Z.value h x * readerAt A V x) := by
  simp_rw [layered_eq,avg.commute S.large.support I.sites]
  rw [avg.commute S.smallPart.support I.sites]
  exact avg.congr fun x _ => contribution_eq V S R h Z x

include call hc hd ha he hu hv hm hq hl

theorem layer_cost :
    |layered V S R u v h Z - H.fromBranches V S R u v Z| ≤ exp (b^12) * exp (-P p) := by
  apply sum_error Z.table.Q (fun t => (Z.table.branch t).mass_pos.le)
    Z.table.cost (exp_pos _).le
  intro t
  rw [← H.branch_integral V S R u v h Z (Z.table.branch t)]
  exact H.at_cover call hc hd ha V S R u v h Z (Z.table.branch t) he hu hv hm hq hl (Z.table.size t)
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
