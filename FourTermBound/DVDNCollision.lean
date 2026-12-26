module

public import FourTermBound.DVDNExpose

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

namespace Chart
variable (A : Chart p w U)

lemma changed (u : Inputs A) (i : Fin I.n) (j : Fin A.total) (x y : ℤ) (z : Pt A.total) :
    A.place (A.replace u i j x) z i - A.place (A.replace u i j y) z i = (x-y)*z j := by
  simp only [place,replace,avg.reset,Function.update_self,Function.update_of_ne
    (show (none : Option (Fin A.total)) ≠ some j by simp),add_sub_add_left_eq_sub,
    ← sum_sub_distrib]
  rw [sum_eq_single j]
  · simp;ring
  · intro k _ h
    have hk : some k ≠ some j := fun he => h (Option.some.inj he)
    simp [hk]
  · simp

def collide (z : Pt A.total × Pt A.total) (u : Inputs A) :=
  z.1 ≠ z.2 ∧ A.place u z.1 = A.place u z.2

theorem collision (call : Call p C δ w t I f U) (z : Pt A.total × Pt A.total) :
    (A.prior call).prob (A.collide z) ≤ exp (-(P p^12)) := by
  let i : Fin I.n := ⟨0,call.dim⟩
  by_cases hv : z.1 = z.2
  · apply (A.prior call).cap (exp_pos _).le
    intro u _
    simp [collide,hv,(exp_pos _).le]
  obtain ⟨j,hj⟩ : ∃ j, z.1 j ≠ z.2 j := Function.ne_iff.mp hv
  apply A.rare call i (some j)
  intro u x y hx hy
  have he := A.changed u i j x y z.1
  rw [hx.2,hy.2,A.changed] at he
  exact sub_eq_zero.mp ((mul_eq_mul_left_iff.mp he).resolve_left (Ne.symm hj))

end Chart
end DN
end FourTerm
