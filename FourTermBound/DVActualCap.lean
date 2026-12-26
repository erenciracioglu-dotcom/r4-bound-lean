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

variable {y₀ : ActualTable A j}

variable {F : ActualTable A j → Table I.n j → ℝ} {W : Table I.n j → ℝ}


/-- Absolute cap after integrating the actual block. Approximation
errors here are paid relative to the output atoms. -/
theorem loaded_bound (hb : B p ≤ b) (hE : b^100 ≤ E p) (hd : DualBounds A b)
    (hv : DI.Slice b A.box V) (hx : x ∈ cubes j (longer (A:=A) V))
    (h : passes D hj b x) (hy₀ : y₀ ∈ cubes j (actual (A:=A) V))
    (hp : Projection call V b Φ x y₀ F W) (hz : Z ∈ siteCubes I j) :
    ‖cavg (cubes j (actual (A:=A) V)) (loaded x (pattern x y₀) F Z)‖ ≤ exp (b^23) := by
  have hl := A.big.trans hb
  by_cases hc : ∀ s, innerSite A (site (I:=I) Z s)
  · have hw : ‖combined hj x y₀ W Z‖ ≤ exp (b^21) := by
      rw [combined,Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (spatial_cap call hb (actual_inside hv hx hy₀) h Z)
        (hp.regular.cap Z hz) (abs_nonneg _) (exp_pos _).le).trans
        (two_cost hl (by decide) (by decide))
    have hu (y : ActualTable A j) (hy : y ∈ cubes j (actual (A:=A) V)) :
        ‖loaded x (pattern x y₀) F Z y‖ ≤ exp (b^22)*‖tagged x (pattern x y₀) Z y‖ := by
      rw [loaded,norm_mul]
      by_cases he : pattern x y = pattern x y₀
      · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hs : exp (-(b^40)) ≤ exp (b^21) :=
          exp_monotone ((neg_nonpos.mpr (by positivity)).trans (by positivity))
        exact (norm_le_norm_sub_add _ (combined hj x y₀ W Z)).trans
          ((add_le_add ((close_weight call hb hE hv hx h hp hy he hz).trans hs) hw).trans
            (shift_cost hl (by decide)))
      simp [tagged,he]
    apply (cavg.norm_le_avg _ _).trans
    apply (avg.mono hu).trans
    rw [avg.mul]
    exact (mul_le_mul_of_nonneg_left (mass_bound call hj hv hb hd (pattern x y₀) hc)
      (exp_pos _).le).trans (two_cost hl (by decide) (by decide))
  have hw : W Z = 0 := by_contra fun hn => hc (hp.regular.support Z hz hn)
  rw [cavg.congr (fun y hy => away_loss call (hj:=hj) hp hy hz hc)]
  simp only [combined,hw,mul_zero,Complex.ofReal_zero,zero_mul,cavg.const (present _ _),norm_zero]
  exact (exp_pos _).le

end LiftLaw
end DN
end FourTerm
