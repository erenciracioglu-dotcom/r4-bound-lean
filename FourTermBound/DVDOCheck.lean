module

public import FourTermBound.DVDOExpansion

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
variable {x : LongTable A j} {hj : j ≤ 3}

open MeasureTheory

/-- A one-point measure always satisfies the integral interface with
the original density. No smoothing or expansion follows from this fact. -/
theorem fixed_trivial (D : Products p A.a (DS.rest p A.a)) (hj : j ≤ 3)
    (b : ℝ) (V : Progressions A.total) :
    H.FiberData D hj b V (fun _ => H.density) := by
  intro X _ _
  refine ⟨Measure.dirac 0,inferInstance,?_,?_⟩
  · rw [ae_dirac_eq,Filter.eventually_pure]
    intro s
    funext k
    simp [DM.readAt]
  intro Y
  exact ⟨integrable_dirac (by simp),by simp⟩

/-- Empty residue assignments require no terms. -/
theorem unused (x : LongTable A j) (m : Assign A j (modulus x))
    (h : ∀ y ∈ cubes j (actual (A:=A) V), pattern x y ≠ m) :
    Expansion call V b Φ x m := by
  refine ⟨0,fun _ => 0,fun _ _ _ => 1,by simp; positivity,fun _ _ => Twist.one A _,?_⟩
  intro g _
  have he : assigned call V g Φ x m = 0 := by
    rw [assigned,cavg,sum_eq_zero,zero_div]
    exact fun y hy => ite_eq_right (h y hy)
  simp [he]
  positivity

end LiftLaw
end DN
end FourTerm
