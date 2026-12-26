module

public import FourTermBound.DVCentered

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



open Filter
variable {D : Vec O.a → ℝ}

def reach (x : ℝ) := exp (-(x^4))

/-- A normalized motion in the chart. The full shift in W may involve a
large integer translation. Only the residual divided by v is small. -/
def Motion (O : Outputs S) : Prop :=
  ∀ y : Vec O.a, Bounded y (reach (B p)) →
    ∃ (z u : Vec d), U.W.mem z ∧ Bounded u (1/4) ∧
      (∀ j, ∃ a : ℤ, z j = chartWidth (B p) w * u j + a) ∧
      Bounded (mat O.E u - y) (exp (-(3*E p)))

lemma mat_plus {a : ℕ} (A : Fin a → Vec d) (u v : Vec d) :
    mat A (u+v) = mat A u + mat A v := by
  funext j
  simp only [mat,Pi.add_apply,mul_add,sum_add_distrib]

lemma return_local {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/100)
    {x z u : Vec d} (hu : Bounded u (1/4))
    (hz : ∀ j, ∃ a : ℤ, z j = v * u j + a)
    (he : cutoff (arg (x+z) v) ≠ 0) :
    block x v ∧ arg (x+z) v = arg x v + u := by
  have h' (j : Fin d) :
      |residual (x j)| ≤ v ∧ residual ((x+z) j) = residual (x j)+v*u j := by
    obtain ⟨a,ha⟩ := hz j
    have ht := cutoff_stop he j
    rw [arg,abs_div,abs_of_pos hv,div_le_iff₀ hv] at ht
    have hb : |x j - ((nearest ((x+z) j) - a : ℤ):ℝ)| ≤ v := by
      have he' : x j - ((nearest ((x+z) j) - a : ℤ):ℝ) = residual ((x+z) j) - v*u j := by
        rw [Int.cast_sub,residual,Pi.add_apply,ha];ring
      rw [he']
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_pos hv]
      linarith only [ht,mul_le_mul_of_nonneg_left (hu j) hv.le,hv]
    have h₀ := nearest_eq (hb.trans_lt (by linarith only [hv']))
    constructor
    · rw [residual,h₀];exact hb
    · rw [residual,residual,h₀,Int.cast_sub,Pi.add_apply,ha]
      ring
  refine ⟨fun j => (h' j).1,?_⟩
  funext j
  rw [Pi.add_apply,arg,arg,(h' j).2,add_div,mul_div_cancel_left₀ _ hv.ne']

end DT
end FourTerm
