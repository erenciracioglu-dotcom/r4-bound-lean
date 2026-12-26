module

public import FourTermBound.DVOneInput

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

include call hc

lemma ticket_digits (hl : J.input L ≠ 0) : G.words (ticket G L) = G.digitAt L :=
  funext fun m => (H.identifies call hc (H.live call hc hl) m).1

lemma small_error (hl : J.input L ≠ 0) {v : Word A.total} (hv : Allowed A v) (k) :
    |readR v (errorAt A L) k| ≤ chartWidth (B p) w / 10 := by
  have ht := H.live call hc hl
  let q := G.argument L (ticket G L) (G.labelAt L)
  have he (m) : G.code.displacement (q m) (G.words (ticket G L) m) = errorAt A L m := by
    unfold q
    rw [G.at_target (H.ticket_digits call hc hl),H.ticket_digits call hc hl]
    exact G.code.residual_identity (centered_inside L m) (nearestAt A L m)
  have ha := H.displaced call hc ht.1 (q:=q) ht.2 hv k
  rw [displacement,read_lift,← read_linear,← read_linear,← readR_add] at ha
  rw [← funext he]
  exact ha

theorem localized (hl : J.input L ≠ 0) (z : Pt A.total) (hz : z ∈ A.box.sites) :
    bounds (fun k => DM.readAt L.val (A.homogeneous z) k/2) A.b (chartWidth (B p) w) := by
  intro k
  let v := atMono (A.homogeneous z)
  refine ⟨readZ v (nearestAt A L) k,?_⟩
  have ht : readR v (errorAt A L) k = readR v (centeredAt A L) k -
      (readZ v (nearestAt A L) k:ℝ) := by
    simp only [errorAt,readR_at,readZ_at,Int.cast_sum,Int.cast_mul,Pi.sub_apply,lift,
      mul_sub,sum_sub_distrib]
  have hh := H.small_error call hc hl (site_allowed hz) k
  rw [ht,centered_value] at hh
  exact hh.trans (by have hv : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
                     linarith only [hv])

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
