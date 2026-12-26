module

public import FourTermBound.DVActualFilter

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

variable (x₁ : Pt I.n)

def readerAt (A : Chart p w U) (V : Reader I.n d q r) (x : Pt I.n) :=
  V.value x (height A x) (junction A x)

def branchSite (x : Pt I.n) :=
  Segment.base A x * Segment.price A x u v / A.μ *
    (if W.agree x (Smoothing.linear A.deck (height A x)) u v then
      Z.spatial (FourTerm.normalized I x) * S.realMass R h x * readerAt A V x else 0)

include H call hd ha

lemma marked_scan (hm : marked G (actualSheet A u v) (value U.C x₁-A.b)) :
    H.scan V (actualSheet A u v) (FourTerm.normalized I x₁)
      (mat A.row (normalizedError A x₁)) x₁ (Smoothing.linear A.deck (height A x₁)) =
      readerAt A V x₁ := by
  obtain ⟨ho,hv⟩ := (H.marked_read _).mp hm
  have h₀ (i) : readRow (A.O i) (height A x₁) = 0 := congrFun ho i
  rw [scan,H.real_agrees call hd ha x₁ h₀ hv,H.integer_agrees
    (m₀':=Smoothing.linear A.deck (height A x₁)) (fun _ => rfl) h₀ hv]
  rfl

include hc hu hv

lemma branch_site :
    H.observed (actualSheet A u v) (H.sectionValue V S R u v h Z W)
      x₁ (FourTerm.normalized I x₁) (value U.C x₁ + -A.b) = branchSite V S R u v h Z W x₁ := by
  have hn := H.section_narrow call hc S u v hu hv (W:=H.sectionValue V S R u v h Z W
    x₁ (FourTerm.normalized I x₁)) (fun _ _ hh => H.section_range V S R u v h Z W hh)
  rw [H.observed_site call hd ha u v x₁ hn,sectionValue,branchSite]
  by_cases hm : marked G (actualSheet A u v) (value U.C x₁-A.b)
  · rw [H.marked_scan call hd ha V u v x₁ hm]
    rfl
  rw [H.price_marked u v x₁,ite_eq_right (not_and.mpr fun h _ => hm h),zero_div,
    zero_mul,zero_mul]

include he h₁ h₂
open DM.Joint

theorem retain_compare (hp : 0 < Q) (hs : (Q:ℝ) ≤ exp (P p)) :
    |avg I.sites (branchSite V S R u v h Z W) -
      independentMean Q (exactMean A Q (H.sectionValue V S R u v h Z W))| ≤ exp (-P p) := by
  have ht := H.section_test call hc V S R u v h Z W h₁ h₂ he hu hv
  have hj := H.transport call hd ha ht hp hs
  rw [siteAvg] at hj
  simp_rw [H.branch_site call hc hd ha V S R u v h Z W hu hv] at hj
  exact hj
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
