module

public import FourTermBound.DVInsideZero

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
variable (call : Call p C δ w t I f U)
  {D : Products p A.a (DS.rest p A.a)} {hj : 0 ≤ 3} {X : Table A.total 0}
  {x : LongTable A 0} {y : ActualTable A 0} {V : Progressions A.total}

variable {Z Z' : Table I.n 0} {r : ℝ}

variable {q : ℕ} {e : Assign A 0 q} {m₀ : Assign A 0 (modulus x)}
  {Φ : Table A.total 0 → A.Coeff → ℝ} {g : Face 0 → Pt I.n → ℂ}

variable {y₀ : ActualTable A 0}

variable {F : ActualTable A 0 → Table I.n 0 → ℝ} {W : Table I.n 0 → ℝ}


variable (H : LiftLaw A)

lemma score_zero (g : Face 0 → Pt I.n → ℂ) (V : Progressions A.total) :
    (H.score call V g).re =
      (H.law call).apply (fun R => avg V.support (fun z => (g ∅ (R.R.site z)).re)) := by
  simp only [score,Rule.re,dot_average,prod_zero_face,dot_face,cavg.re]

/-- One-site bound at a fixed center for any qualifying slice.
The loss in b allows use of the actual-block product estimate. -/
def Single (H : LiftLaw A) (call : Call p C δ w t I f U) (b : ℝ) : Prop :=
  ∀ V, DI.Slice b A.box V → ∀ (R : Pt I.n → ℝ) (L : ℝ), 0 < L →
    (∀ x ∈ I.sites, |R x| ≤ L) →
    (H.law call).apply (fun Q => avg V.support (fun z => |R (Q.R.site z)|)) ≤
      exp (b^23)*avg I.sites (fun x => |R x|) + L*(2*tol p)

theorem Projected.single (hb : B p ≤ b) (hE : b^100 ≤ E p) (hd : DualBounds A b)
    (hp : H.Projected call b) : H.Single call b := by
  intro V hv R L hl hR
  let g : Face 0 → Pt I.n → ℂ := fun _ x =>
    if x ∈ I.sites then ((|R x|/L:ℝ):ℂ) else 0
  have hg (s x) : ‖g s x‖ ≤ 1 := by
    unfold g
    split
    next hx =>
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_one hl]
      exact hR x hx
    simp
  have he (x) (hx : x ∈ I.sites) : L*(g ∅ x).re = |R x| := by
    rw [show g ∅ x = ((|R x|/L:ℝ):ℂ) from ite_eq_left hx,Complex.ofReal_re,
      mul_div_cancel₀ _ hl.ne']
  have hj : L * avg I.sites (fun x => ‖g ∅ x‖) = avg I.sites (fun x => |R x|) := by
    rw [← avg.mul]
    apply avg.congr
    intro x hx
    rw [show g ∅ x = ((|R x|/L:ℝ):ℂ) from ite_eq_left hx,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_div_cancel₀ _ hl.ne']
  have hh : L*(H.score call V g).re =
      (H.law call).apply (fun Q => avg V.support (fun z => |R (Q.R.site z)|)) := by
    rw [score_zero,← Rule.mul]
    refine Rule.congr _ fun Q _ => ?_
    rw [← avg.mul]
    exact avg.congr fun z hz => he _ (Q.R.into (hv.subset hz))
  rw [← hh,← hj,mul_left_comm _ L,← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (projected_zero call H hb hE hd hp hv hg)) hl.le

end LiftLaw
end DN
end FourTerm
