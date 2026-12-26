module

public import FourTermBound.DVTicketPrice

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

open Geometry
variable {s : Tickets A β} {h : Mono A.total × γ → ℤ}
  (hc : H.Columns)

def validDigits (G : J.Geometry (Sheets A β)) (L : A.Coeff) :=
  G.words (ticket G L) = G.digitAt L

def residualCoords (J : Presentation A γ (Tickets A β)) (L : A.Coeff) (m : Mono A.total) :=
  J.axes.coords (errorAt A L m)

def prefactor (A : Chart p w U) :=
  (A.μ⁻¹ * Lottery.discreteScale A)^Fintype.card (Mono A.total)

def flat (L : A.Coeff) :=
  prefactor A * (H.large.normalPrice J.D (ticket G L) * ∏ i, atRow J (residualCoords J L) i)

def candidate (L : A.Coeff) := if validDigits G L then H.flat L else 0

lemma flat_eq (L : A.Coeff) :
    H.flat L = H.large.ticketPrice J.D (ticket G L) * costAt J (residualCoords J L) := by
  rw [flat,H.large.scale_price,costAt,H.volume,prefactor]
  simp only [mul_pow]
  ring

include call

theorem flat_nn (L : A.Coeff) : 0 ≤ H.flat L := by
  rw [H.flat_eq]
  exact mul_nonneg (H.large.ticket_nn call _ _) (Geometry.cost_nn _ _)

theorem candidate_nn (L : A.Coeff) : 0 ≤ H.candidate L := by
  unfold candidate
  split
  · exact H.flat_nn call _
  exact le_rfl

include hc

theorem represents (L : A.Coeff) : ENNReal.ofReal (H.candidate L) = J.input L := by
  rw [candidate]
  split
  next hh =>
    rw [H.only_term call hc,term,H.weights,H.large.exact_price,H.flat_eq,
      ENNReal.ofReal_mul (H.large.ticket_nn call _ _)]
    have he : G.argument L (ticket G L) (G.labelAt L) = residualCoords J L :=
      funext (G.at_target hh)
    rw [he]
  next hh =>
    rw [ENNReal.ofReal_zero]
    exact Eq.symm (Classical.byContradiction fun he => hh (H.ticket_digits call hc he))

theorem positive (hl : 0 < H.candidate L) : J.input L ≠ 0 := by
  rw [← H.represents call hc]
  exact (ENNReal.ofReal_pos.mpr hl).ne'

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
