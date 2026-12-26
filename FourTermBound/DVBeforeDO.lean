module

public import FourTermBound.DVDOCheck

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
open Cubes Cubes.Count
variable (H : LiftLaw A) (call : Call p C δ w t I f U) {j : ℕ}
  {X : Cubes.Data A.total j}
variable {g : Face j → Pt I.n → ℂ} {V : Progressions A.total}
  {D : Products p A.a (DS.rest p A.a)}
variable {r : ℝ} {Φ : Table A.total j → A.Coeff → ℝ}

/-- Remaining analytic part of DO. After fixing the long tuple and
the residues, the actual weighted average must have the displayed
expansion into products of site twists. Only attained assignments are used. -/
def FiberExpansion (H : LiftLaw A) (call : Call p C δ w t I f U) (b : ℝ) :=
  ∃ D : Products p A.a (DS.rest p A.a),
    ∀ (j : ℕ) (hj : j ≤ 3) (V : Progressions A.total), DI.Slice b A.box V →
    ∃ Φ, H.FiberData D hj b V Φ ∧
      ∀ x ∈ cubes j (longer (A:=A) V), passes D hj b x →
        ∀ y ∈ cubes j (actual (A:=A) V), Expansion call V b Φ x (pattern x y)

/-- DO (2) at budget b, conditional on the calculation and expansion
of the fiber averages above. The supremum is expressed by testing
each common upper bound on the twisted spatial scores. -/
theorem compare_cubes (hb : B p ≤ b) (hb' : b^3 ≤ P p)
    (h : H.FiberExpansion call b) : H.Comparison call b := by
  obtain ⟨D,hD⟩ := h
  intro j hj V hv g hg r hr
  obtain ⟨Φ,hf,he⟩ := hD j hj V hv
  apply H.combine_scores call hj hv hb hb' hf hg hr
  intro x hx hp
  apply reassemble hb hp _ hg hr
  intro m
  by_cases hm : ∃ y ∈ cubes j (actual (A:=A) V), pattern x y = m
  · obtain ⟨y,hy,rfl⟩ := hm
    exact he x hx hp y hy
  exact unused call x m (fun y hy hh => hm ⟨y,hy,hh⟩)

end LiftLaw
end DN

end FourTerm
