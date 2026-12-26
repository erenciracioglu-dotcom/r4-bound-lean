module

public import FourTermBound.DVDOAverage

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

theorem projected_comparison (H : LiftLaw A) (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hd : DualBounds A b) (hp : H.Projected call b) : H.Comparison call b := by
  have hh : 1 ≤ b := by linarith only [hb,A.big]
  have he : E p ≤ P p :=
    (le_self_pow₀ (by linarith only [dm_long call.forecast.large]) (by decide : (2:ℕ) ≠ 0)).trans
      call.late.size.1
  have ht := ((pow_le_pow_right₀ hh (by decide : 3 ≤ 100)).trans hE).trans he
  exact H.weighted_comparison call hb ht hd (Projected.weighted call H hb hE hd hp)

end LiftLaw
end DN

end FourTerm
