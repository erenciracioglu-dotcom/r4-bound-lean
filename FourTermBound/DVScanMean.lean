module

public import FourTermBound.DVSplitSegment
public import FourTermBound.DVScanBill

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

variable (hq : 0 < q) (hl : (q:ℝ) ≤ exp (b^20000)) (hm : q ∣ cover p w)
  (he : b^40002 ≤ E p) (ht : ∀ z ∈ A.box.sites, TracksAt R z)
  {g : Pt I.n → ℝ} (hg : V.Realizes A g)

def idealAverage :=
  avg S.smallPart.support fun u => avg S.large.support fun v => H.oneIdeal V S R u v

include call hc hd ha hq hl hm he ht hg

theorem at_actual (hu : u ∈ S.smallPart.support) (hv : v ∈ S.large.support) :
    |(avg S.indices.support fun s => g (R.R.site (paramSite A s u v))) -
      H.oneIdeal V S R u v| ≤ exp (-(b^40001)) := by
  have hB := A.big.trans S.room
  have h₁ : 1 ≤ b := by linarith only [hB]
  have hE := (le_self_pow₀ h₁ (by decide : (40002:ℕ) ≠ 0)).trans he
  have hq' := hl.trans (exp_monotone ((pow_le_pow_right₀ h₁ (by decide : 20000 ≤ 40002)).trans he))
  obtain ⟨h₀,h₁'⟩ := clean_fee hB (call.capacity.trans S.room) S.room he
  have hc' := S.hybrid_cost R call hE hq hq' hm (H.integrand_hybrid call hc V S R u v) h₀
  apply (abs_sub_le _ _ _).trans
  apply le_trans (add_le_add _ hc') h₁'
  rw [← avg.sub]
  apply avg.abs_le S.indices.present
  intro s hs
  have hz := S.site_of_labels hs hu hv
  exact H.individual call hc hd ha V S R s u v hg (R.R.into hz) (ht _ hz)

theorem sampled_ideal :
    |(avg S.V.support fun z => g (R.R.site z)) - H.idealAverage V S R| ≤
      exp (-(b^40001)) := by
  rw [S.separate,idealAverage,← avg.sub]
  apply avg.abs_le S.smallPart.present
  intro u hu
  rw [← avg.sub]
  apply avg.abs_le S.large.present
  intro v hv
  exact H.at_actual call hc hd ha V S R u v hq hl hm he ht hg hu hv

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
