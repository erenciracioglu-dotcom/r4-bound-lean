module

public import FourTermBound.DVXSquareAmbient
public import FourTermBound.DVEdgeTest

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.LiftLaw DP DT Cubes Cubes.Count
open scoped ComplexConjugate

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {A : Chart p w U} {b : ℝ}
variable {h : Pt I.n → ℝ}

/-- The quiet part of an affine model, normalized, against a twist times a phase. -/
lemma phase_quiet (hq : Quiet I.sites (TwistPhase A ((b^32)^60)) (rate b) h)
    {τ χ : Pt I.n → ℂ} (hτ : Twist A ((b^32)^60) τ) (hχ : Phase I.n χ) :
    ‖cavg I.sites (fun x => normalizedTest (I:=I) b h x * τ x * χ x)‖ ≤ rate b := by
  have hh : 1 ≤ level b := one_le_exp (by positivity)
  have he (x) : normalizedTest (I:=I) b h x * τ x * χ x =
      (↑((level b)⁻¹):ℂ)*((τ x * χ x)*(h x:ℂ)) := by
    rw [normalizedTest,Complex.ofReal_div,Complex.ofReal_inv]
    ring
  simp only [he,cavg.mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (level_pos b))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hh)).trans
    (hq _ ⟨τ,χ,hτ,hχ,fun _ => rfl⟩)

lemma twisted_cap (hh : ∀ x, |h x| ≤ level b) {τ : Pt I.n → ℂ} {r : ℝ}
    (hτ : Twist A r τ) (x : Pt I.n) (hx : x ∈ I.sites) :
    ‖normalizedTest (I:=I) b h x * τ x‖ ≤ 1 :=
  (norm_mul_le _ _).trans
    ((mul_le_mul (edge_test_cap hh x) (hτ.1 x hx) (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1))

/-- The ambient condition of DO at order two for the quiet part of an affine
model: its twisted averages over the parallelograms of the box are small. -/
theorem square_tests (hh : ∀ x, |h x| ≤ level b)
    (hq : Quiet I.sites (TwistPhase A ((b^32)^60)) (rate b) h) :
    Tests A 2 (b^32) (fun _ => normalizedTest (I:=I) b h) (2^I.n * (rate b * rate b)) := by
  intro τ ht
  unfold spatialScore
  rw [square_avg (spatialBox I) (fun s x => normalizedTest (I:=I) b h x * τ s x),spatial_set]
  refine box_square_bound I (fun x => normalizedTest (I:=I) b h x * τ ∅ x)
    (fun x => normalizedTest (I:=I) b h x * τ {0} x)
    (fun x => normalizedTest (I:=I) b h x * τ {1} x)
    (fun x => normalizedTest (I:=I) b h x * τ univ x) ?_ ?_ ?_ ?_
  · exact fun x hx => twisted_cap hh (ht {0}) x hx
  · exact fun x hx => twisted_cap hh (ht {1}) x hx
  · exact fun χ hχ => phase_quiet hq (ht ∅) hχ
  · exact fun χ hχ => phase_quiet hq (ht univ) hχ

end DX
end FourTerm
