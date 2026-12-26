module

public import FourTermBound.DVUnfoldSupport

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
variable (a' : Axis A → ℤ) (v : Vec d)

variable (R : Pt A.a → Vec A.a → ℝ)

variable {a' v R}
include call

theorem packet_trace (hv : U.W.mem v) (hs : H.Narrow a' R) :
    Reindex.Trace H.ordering H.large.size J.M (aligns G a' v) R
      (fun u t => H.packet R a' (H.placed v u t)) := by
  intro c u t
  let z := H.placed v u t
  let L := gridPart G z
  let h₀ := H.offsetDeck u z
  let T := H.term a' v R u t
  have he (l h) (hn : T l h ≠ 0) : marked G a' z ∧ l = L ∧ h = h₀ :=
    H.isolate call hs hv hn
  have h₁ (l) (hl : l ≠ L) : (∑' h, ENNReal.ofReal (c * T l h)) = 0 := by
    have hh (h) : T l h = 0 := by by_contra hn; exact hl (he _ _ hn).2.1
    simp only [hh,mul_zero,ENNReal.ofReal_zero,tsum_zero]
  have h₂ (h) (hh : h ≠ h₀) : ENNReal.ofReal (c*T L h) = 0 := by
    have hx : T L h = 0 := by by_contra hn; exact hh (he _ _ hn).2.2
    rw [hx,mul_zero,ENNReal.ofReal_zero]
  rw [H.packet_factor]
  change ENNReal.ofReal (c * H.packet R a' z) =
    _ * ∑' l, ∑' h, ENNReal.ofReal (c * T l h)
  rw [tsum_eq_single L h₁,tsum_eq_single h₀ h₂,packet]
  by_cases hm : marked G a' z
  · have ha : T L h₀ = R (H.modPart z) (H.realPart z) := H.central_term hm
    have hμ := (exp_pos _).trans_le A.mass
    have h₀' := mul_nonneg (inv_pos.mpr hμ).le (discrete_scale A)
    rw [ite_eq_left hm,ha,mul_left_comm c,ENNReal.ofReal_mul h₀']
  have ha : T L h₀ = 0 := by by_contra hn; exact hm (he _ _ hn).1
  rw [ite_eq_right hm,ha,mul_zero,ENNReal.ofReal_zero,mul_zero]
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
