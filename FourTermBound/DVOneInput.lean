module

public import FourTermBound.DVInputTerms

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

def ticket (G : J.Geometry (Sheets A β)) (L : A.Coeff) : Tickets A β :=
  fun i m => G.digitAt L m (.inl i)

include call hc

lemma identifies (hl : G.Live L s h) (m : Mono A.total) :
    G.words s m = G.digitAt L m ∧
      (∀ i, h (m,i) = G.labelAt L (m,i)) ∧
      ∀ k, |errorAt A L m k| ≤ chartWidth (B p) w/10 := by
  have hw : chartWidth (B p) w/10 < 1/2 := by
    linarith only [(chart_bounds A.big call.width).2,call.narrow]
  have he := G.code.identify (centered_inside L m) hw (z:=G.words s m)
    (b:=fun i => h (m,i)) (u:=G.argument L s h m) rfl
    (H.at_coefficient call hc hl.1 (q:=G.argument L s h) hl.2 m)
  exact ⟨he.1,fun i => congrFun he.2.1 i,he.2.2⟩

theorem unique_input (hl : G.Live L s h) : s = ticket G L ∧ h = G.labelAt L := by
  constructor
  · funext i m
    have he := congrFun (H.identifies call hc hl m).1 (.inl i)
    rw [H.draws] at he
    exact he
  funext p
  exact (H.identifies call hc hl p.1).2.1 p.2

theorem only_term (L : A.Coeff) : J.input L = G.term L (ticket G L) (G.labelAt L) := by
  rw [G.sum_terms,tsum_eq_single (ticket G L),tsum_eq_single (G.labelAt L)]
  · intro h hh
    exact Classical.byContradiction fun he => hh (H.unique_input call hc (G.term_live he)).2
  intro s hs
  have hh (h) : G.term L s h = 0 :=
    Classical.byContradiction fun he => hs (H.unique_input call hc (G.term_live he)).1
  simp [hh]

theorem live (hl : J.input L ≠ 0) : G.Live L (ticket G L) (G.labelAt L) :=
  G.term_live (by rw [← H.only_term call hc]; exact hl)

theorem charted (hl : J.input L ≠ 0) : A.charted L := by
  intro s t k
  rw [← error_mon]
  apply ((H.identifies call hc (H.live call hc hl) (mon s t)).2.2 k).trans
  linarith only [(chart_bounds A.big call.width).2,call.narrow]

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
