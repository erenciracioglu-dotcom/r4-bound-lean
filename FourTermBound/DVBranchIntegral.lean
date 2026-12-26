module

public import FourTermBound.DVReadingLaw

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

def evaluate (D : Vec I.n → ℝ) := ∫ Y, Z.spatial Y * D Y ∂cubeLaw I.n

lemma spatial_cont : Continuous Z.spatial := by
  have hi : LipschitzWith ⟨exp ((b^1800)^32),(exp_pos _).le⟩ Z.ramp.val := by
    apply LipschitzWith.of_dist_le_mul
    intro Y Y'
    rw [Real.dist_eq]
    apply Z.ramp.lip _ _ _ dist_nonneg
    intro i
    rw [← Real.norm_eq_abs,← Pi.sub_apply,dist_eq_norm]
    exact norm_le_pi_norm _ _
  exact continuous_const.mul hi.continuous

lemma spatial_expect {D : Vec I.n → ℝ} (hc : Continuous D) (hb : ∀ Y, |D Y| ≤ 1) :
    Expected (cubeLaw I.n) (fun Y => Z.spatial Y * D Y) (evaluate S R Z D) := by
  apply Expected.start
  apply Integrable.of_bound ((spatial_cont S R Z).mul hc).aestronglyMeasurable (S.plane R).jac
  filter_upwards with Y
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb Y)).trans (Z.spatial_le Y)

lemma branch_integral :
    independentMean (cover p w) (exactMean A (cover p w) (H.sectionValue V S R u v h Z W)) =
      evaluate S R Z (H.inBranch V S R u v W) := by
  unfold independentMean exactMean evaluate inBranch
  simp only [H.open_section,avg.mul]

def fromBranches :=
  Z.table.Q.apply fun t => (Z.table.branch t).mass *
    evaluate S R Z (H.inBranch V S R u v (Z.table.branch t))

lemma read_expect :
    Expected (cubeLaw I.n) (fun Y => Z.spatial Y * H.partialRead V S R u v Z Y)
      (H.fromBranches V S R u v Z) := by
  have ht := Expected.rule Z.table.Q fun t _ =>
    (spatial_expect S R Z (H.inBranch_cont V S R u v (Z.table.branch t))
      (H.inBranch_cap V S R u v (Z.table.branch t))).mul (Z.table.branch t).mass
  simp only [mul_left_comm (DQ.Branch.mass _) (Z.spatial _),Rule.mul] at ht
  exact ht

include hm in
theorem restore_load :
    |H.fromBranches V S R u v Z - evaluate S R Z (H.full V S R u v)| ≤
      (S.plane R).jac * exp (-((b^1800)^24)) := by
  have h₁ := H.read_expect V S R u v Z
  have h₂ := spatial_expect S R Z (H.full_cont V S R u v) (H.full_cap V S R u v)
  rw [← h₁.value,← h₂.value,← integral_sub h₁.finite h₂.finite,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C:=(S.plane R).jac * exp (-((b^1800)^24))) _).trans
  · simp
  filter_upwards with Y
  rw [Real.norm_eq_abs,← mul_sub,abs_mul]
  exact mul_le_mul (Z.spatial_le Y) (H.cover_close V S R u v Z hm Y) (abs_nonneg _)
    (S.plane R).jac_nn
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
