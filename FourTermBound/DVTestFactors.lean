module

public import FourTermBound.DVActualSupport
public import FourTermBound.DVFrontControl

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

def sectionValue (x : Pt I.n) (Y : Vec I.n) (m : Pt A.a) (y : Vec A.a) :=
  if W.agree x m u v then
    Z.spatial Y * R.D.massAt S.paired h S.room y *
      H.scan V (actualSheet A u v) Y y x m else 0

lemma section_range {x Y m y} (hn : H.sectionValue V S R u v h Z W x Y m y ≠ 0) :
    ∀ i, |y i| ≤ axisCost p := by
  apply R.D.mass_range S.paired h S.room
  intro he
  exact hn (by simp [sectionValue,he])

include call in
lemma spatial_pair (ht : 0 ≤ s₁) (hy : ∀ i, |Y₁ i-Y₂ i| ≤ s₁) :
    Controlled b 57602 s₁ (Z.spatial Y₁) (Z.spatial Y₂) := by
  have h₁ := Controlled.preserve ht
    ((abs_of_nonneg (S.plane R).jac_nn).trans_le (S.safe R call).jac)
  have hv := Z.ramp.lip _ _ _ ht hy
  rw [← pow_mul] at hv
  have hl := A.big.trans S.room
  exact h₁.times (unit_control hl (Z.ramp.cap _) (Z.ramp.cap _) hv)
    hl ht (by decide : 13 < 57601) (by decide)

lemma mass_pair (ht : 0 ≤ s₁) (hy : ∀ i, |y₁ i-y₂ i| ≤ s₁) :
    Controlled b 13 s₁ (R.D.massAt S.paired h S.room y₁) (R.D.massAt S.paired h S.room y₂) := by
  have he := increase (A.big.trans S.room) (by decide : 12 ≤ 13)
  exact ⟨(R.D.massAt_cap S.paired h S.room _).trans he,(R.D.massAt_cap S.paired h S.room _).trans he,
    R.D.massAt_lip S.paired h S.room ht hy⟩

include call hc S in
lemma scan_pair (ht : 0 ≤ s₁) (hy : ∀ i, |Y₁ i-Y₂ i| ≤ s₁) (hz : ∀ i, |y₁ i-y₂ i| ≤ s₁)
    (x : Pt I.n) (m : Pt A.a) :
    Controlled b 20001 s₁ (H.scan V a' Y₁ y₁ x m) (H.scan V a' Y₂ y₂ x m) := by
  have hl := A.big.trans S.room
  have he : 1 ≤ exp (b^20001) := one_le_exp (by positivity)
  refine ⟨(H.scan_cap _ _ _ _ _ _).trans he,(H.scan_cap _ _ _ _ _ _).trans he,?_⟩
  apply (H.scan_lip call hc V a' ht hy hz x m).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht
  have hh : 1+2*(d:ℝ) ≤ exp (b^2) := by
    nlinarith only [hl,call.capacity.trans S.room,add_one_le_exp (b^2)]
  exact (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans (two_cost hl (by decide) (by decide))

include call hc in
theorem section_pair (ht : 0 ≤ s₁) (hy : ∀ i, |Y₁ i-Y₂ i| ≤ s₁) (hz : ∀ i, |y₁ i-y₂ i| ≤ s₁)
    (x : Pt I.n) (m : Pt A.a) :
    Controlled b 60000 s₁ (H.sectionValue V S R u v h Z W x Y₁ m y₁)
      (H.sectionValue V S R u v h Z W x Y₂ m y₂) := by
  have hl := A.big.trans S.room
  unfold sectionValue
  split
  · have h₁ := (spatial_pair call S R Z ht hy).times (mass_pair S R h ht hz)
      hl ht (by decide : 57602 < 57603) (by decide)
    exact h₁.times (H.scan_pair call hc V _ S ht hy hz x m) hl ht (by decide) (by decide)
  exact Controlled.preserve ht (by rw [abs_zero]; exact (exp_pos _).le)
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
