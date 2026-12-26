module

public import FourTermBound.DVTestFactors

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

include h₁ h₂ in
lemma section_congr {x x' : Pt I.n} {m m' : Pt A.a} (hx : Matches Q x x')
    (hm : Matches Q m m') (Y : Vec I.n) (y : Vec A.a) :
    H.sectionValue V S R u v h Z W x Y m y = H.sectionValue V S R u v h Z W x' Y m' y := by
  have hi := W.agree_congr (hx.mod h₂) (hm.mod h₂) (Matches.same _ u) (Matches.same _ v)
  rw [sectionValue,sectionValue,hi,H.scan_mod V _ Y y (hx.mod h₁) (hm.mod h₁)]

include call hc
lemma section_cont (x : Pt I.n) (Y : Vec I.n) (m : Pt A.a) :
    Continuous (H.sectionValue V S R u v h Z W x Y m) := by
  have hl : LipschitzWith ⟨exp (b^60000),(exp_pos _).le⟩ (H.sectionValue V S R u v h Z W x Y m) := by
    apply LipschitzWith.of_dist_le_mul
    intro y y'
    rw [Real.dist_eq]
    apply (H.section_pair call hc V S R u v h Z W dist_nonneg
      (Y₁:=Y) (Y₂:=Y) (y₁:=y) (y₂:=y') (fun i => by rw [sub_self,abs_zero];exact dist_nonneg)
      _ x m).variation
    intro i
    rw [← Real.norm_eq_abs,← Pi.sub_apply,dist_eq_norm]
    exact norm_le_pi_norm _ _
  exact hl.continuous

include h₁ h₂ he hu hv in
theorem section_test :
    H.SectionTest Q (actualSheet A u v) (H.sectionValue V S R u v h Z W) := by
  have hL := exp_monotone (he.trans (base_time call))
  constructor
  · intro x Y
    constructor
    · intro m m' hm y
      exact H.section_congr V S R u v h Z W h₁ h₂ (Matches.same _ x) hm Y y
    · intro m
      exact (H.section_cont call hc V S R u v h Z W x Y m).measurable
    · intro m y
      exact (H.section_pair call hc V S R u v h Z W (le_refl 0) (Y₁:=Y) (Y₂:=Y)
        (y₁:=y) (y₂:=y) (by simp) (by simp) x m).first.trans hL
    · intro m y hn i
      exact (H.section_range V S R u v h Z W hn i).trans (cost_one A.big)
    intro m y y' r hr hy
    exact (H.section_pair call hc V S R u v h Z W hr (Y₁:=Y) (Y₂:=Y)
      (fun i => by rw [sub_self,abs_zero];exact hr) hy x m).variation.trans
      (mul_le_mul_of_nonneg_right hL hr)
  · intro x Y
    exact H.section_narrow call hc S u v hu hv
      (fun _ _ hn => H.section_range V S R u v h Z W hn)
  intro x x' Y Y' r hx hr hy m z
  rw [H.section_congr V S R u v h Z W h₁ h₂ hx (Matches.same _ m)]
  exact (H.section_pair call hc V S R u v h Z W hr hy (y₁:=z) (y₂:=z)
    (fun i => by rw [sub_self,abs_zero];exact hr) x' m).variation.trans
    (mul_le_mul_of_nonneg_right hL hr)
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
