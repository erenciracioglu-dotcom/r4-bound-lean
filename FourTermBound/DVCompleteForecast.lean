module

public import FourTermBound.DVReadTimes
public import FourTermBound.DVChosenRamp
public import FourTermBound.DVFromForecast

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


include call hc hd ha he
theorem forecast_side (hg : R.Good) (hμ : exp (-(b^6)) ≤ A.μ) :
    H.ForecastSide h S R := by
  intro q hq hl hm V
  have hb := A.big.trans S.room
  have h₁ : 1 ≤ b := by linarith only [hb]
  obtain ⟨Z,hZ⟩ := S.chosen_ramp R call hg
    (le_self_pow₀ h₁ (by decide : (1800:ℕ) ≠ 0))
    ((pow_le_pow_right₀ h₁ (by decide : 1800 ≤ 60000)).trans he)
  have h₀ := H.to_soft call hc hd ha V S R h Z he hm hq hl hg hμ
  have ht : |H.smoothed V S R Z - H.idealAverage V S R| ≤ exp (-(b^(1800*29:ℕ))) := by
    rw [smoothed,idealAverage,← avg.sub,pow_mul]
    apply avg.abs_le S.smallPart.present
    intro u _
    rw [← avg.sub]
    apply avg.abs_le S.large.present
    intro v _
    rw [H.two_parts]
    exact hZ _ (H.full_cont V S R u v) (H.full_cap V S R u v)
  rw [abs_sub_comm]
  exact (abs_sub_le _ _ _).trans
    ((add_le_add h₀ ht).trans (DP.sum_errors hb (by decide) (by decide)))

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
