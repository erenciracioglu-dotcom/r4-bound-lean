module

public import FourTermBound.DVCommonResidue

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

include hl in
lemma modulus_price (hg : (W.g:ℝ) ≤ exp ((b^1800)^25)) :
    ((q * modulusOf S R W:ℕ):ℝ) ≤ exp (b^50000) := by
  have hb := A.big.trans S.room
  rw [modulusOf,Nat.cast_mul,Nat.cast_mul]
  rw [← pow_mul] at hg
  have hh : (S.V.step:ℝ) ≤ exp (b^1) := by rw [pow_one];exact S.fits.step
  have hx := (mul_le_mul hh hg (Nat.cast_nonneg _) (exp_pos _).le).trans
    (two_cost hb (by decide : 1 < 45001) (by decide))
  exact (mul_le_mul hl hx (by positivity) (exp_pos _).le).trans (two_cost hb (by decide) (by decide))

include call hc hd ha hm hq hl he hu hv

theorem at_cover (hg : (W.g:ℝ) ≤ exp ((b^1800)^25)) :
    |avg I.sites (branchSite V S R u v h Z W) -
      independentMean (cover p w) (exactMean A (cover p w) (H.sectionValue V S R u v h Z W))| ≤
      exp (-P p) := by
  let Q := q * modulusOf S R W
  have hp : 0 < Q := Nat.mul_pos hq (Segment.pos S R W)
  have h₁ : q ∣ Q := dvd_mul_right _ _
  have h₂ : modulusOf S R W ∣ Q := dvd_mul_left _ _
  have hb := A.big.trans S.room
  have hs : (Q:ℝ) ≤ exp (P p) := (modulus_price S R W hl hg).trans
    ((increase hb (by decide : 50000 ≤ 60000)).trans (exp_monotone (he.trans (base_time call))))
  have hj := H.retain_compare call hc hd ha V S R u v h Z W h₁ h₂ he hu hv hp hs
  rw [common_mean (A:=A) (F:=H.sectionValue V S R u v h Z W) hp
    (H.section_congr V S R u v h Z W h₁ h₂)
    (H.section_cover V S R u v h Z W hm)] at hj
  exact hj

end CoordinateData
end Presentation
end LiftLaw
end DN

end FourTerm
