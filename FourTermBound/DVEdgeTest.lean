module

public import FourTermBound.DVEdgeProduct
public import FourTermBound.DVTailMean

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
open DP
variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {V : Progressions A.total} {Atom Good : (Pt I.n → ℝ) → Prop}
  {a₀ : Pt I.n → ℝ} (D : Model I.sites (level b) (rate b) Atom Good a₀)

open Cubes Cubes.Count
variable {h : Pt I.n → ℝ}

/-- The degree-one cube on the ambient box has independent endpoints. -/
lemma edge_spatial (u : Pt I.n → ℂ) (τ : Face 1 → Pt I.n → ℂ) :
    spatialScore I (fun _ => u) τ = cavg I.sites (fun z => u z * τ ∅ z) *
       cavg I.sites (fun z => u z * τ {0} z) := by
  unfold spatialScore
  rw [edge_P (spatialBox I) (fun s z => u z*τ s z),spatial_set]

def normalizedTest (b : ℝ) (h : Pt I.n → ℝ) (z : Pt I.n) : ℂ :=
  ↑(h z/level b)

lemma edge_sample (V : Progressions A.total) (h : Pt I.n → ℝ) :
    (H.score (j:=1) call V (fun _ => normalizedTest (I:=I) b h)).re =
      (H.law call).apply (fun R =>
        (avg V.support (fun z => h (R.R.site z) / level b))^2) := by
  rw [score,Rule.re]
  refine Rule.congr _ fun R _ => ?_
  rw [edge_P V (fun _ z => normalizedTest (I:=I) b h (R.R.site z))]
  simp only [normalizedTest,cavg.cast,← Complex.ofReal_mul,Complex.ofReal_re,sq]

lemma edge_test_cap (hh : ∀ x, |h x| ≤ level b) (x) :
    ‖normalizedTest (I:=I) b h x‖ ≤ 1 := by
  rw [normalizedTest,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (level_pos b),div_le_one (level_pos b)]
  exact hh x

lemma edge_quiet (hq : Quiet I.sites (Twist A ((b^32)^60)) (rate b) h)
    (u : Pt I.n → ℂ) (hu : Twist A ((b^32)^60) u) :
    ‖cavg I.sites (fun x => normalizedTest (I:=I) b h x*u x)‖ ≤ rate b := by
  have hh : 1 ≤ level b := one_le_exp (by positivity)
  have he (x) : normalizedTest (I:=I) b h x*u x =
      (↑((level b)⁻¹):ℂ)*(u x*(h x:ℂ)) := by
    rw [normalizedTest,Complex.ofReal_div,Complex.ofReal_inv]
    ring
  simp only [he,cavg.mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (level_pos b))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hh)).trans (hq u hu)

theorem edge_tests (hq : Quiet I.sites (Twist A ((b^32)^60)) (rate b) h) :
    Tests A 1 (b^32) (fun _ => normalizedTest (I:=I) b h) (rate b^2) := by
  intro τ ht
  rw [edge_spatial,norm_mul,sq]
  exact mul_le_mul (edge_quiet hq _ (ht ∅)) (edge_quiet hq _ (ht {0})) (norm_nonneg _)
    (rate_pos b).le

end LiftLaw
end DN
end FourTerm
