module

public import FourTermBound.DVGoodCubes
public import FourTermBound.DVCubeComparison
public import FourTermBound.DVDNDistribution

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

theorem complex_spatial (g : Inputs A → ℂ) :
    (H.law call).capply (fun L => g L.R.inputs) =
    (A.prior call).capply (fun u => g u * H.density (A.coefficients call u)) /
      (H.normalizer call:ℂ) := by
  apply Complex.ext
  · simpa [Rule.re,Complex.div_ofReal_re] using H.spatial call (fun x => (g x).re)
  simpa [Rule.im,Complex.div_ofReal_im] using H.spatial call (fun x => (g x).im)

lemma normalize_cube (g : Inputs A → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1) :
    ‖(H.law call).capply (fun L => g L.R.inputs) -
      (A.prior call).capply (fun u => g u * H.density (A.coefficients call u))‖ ≤ tol p := by
  have he := (div_eq_iff (show (H.normalizer call:ℂ) ≠ 0 by
    exact_mod_cast (H.normalizer_pos call).ne')).mp (H.complex_spatial call g).symm
  rw [he,← mul_one_sub,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  apply le_trans _ (H.normalization call)
  exact mul_le_of_le_one_left (abs_nonneg _) ((H.law call).ccap zero_le_one fun _ _ => hg _)

def average (H : LiftLaw A) (call : Call p C δ w t I f U) (X : Cubes.Data A.total j)
    (g : Face j → Pt I.n → ℂ) :=
  (H.law call).capply (fun L => A.product X g L.R.inputs)

def model (call : Call p C δ w t I f U) (X : Cubes.Data A.total j)
    (g : Face j → Pt I.n → ℂ) (Φ : A.Coeff → ℝ) :=
  (A.prior call).capply (fun u => A.product X g u * Φ (A.coefficients call u))

lemma product_cap (X : Cubes.Data A.total j) {g : Face j → Pt I.n → ℂ}
    (hg : ∀ s x, ‖g s x‖ ≤ 1) (u : Inputs A) : ‖A.product X g u‖ ≤ 1 := by
  rw [Chart.product,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hg _ _)

lemma average_cap (X : Cubes.Data A.total j) {g : Face j → Pt I.n → ℂ}
    (hg : ∀ s x, ‖g s x‖ ≤ 1) : ‖H.average call X g‖ ≤ 1 :=
  (H.law call).ccap zero_le_one fun _ _ => product_cap X hg _

theorem cube_fiber (hj : j ≤ 3) (hx : In X A.box.sites) (hi : Full X)
    {Φ : A.Coeff → ℝ} (hm : DM.Cube.FiberMean (hom X) H.density Φ)
    {g : Face j → Pt I.n → ℂ} (hg : ∀ s x, ‖g s x‖ ≤ 1) :
    ‖H.average call X g - model call X g Φ‖ ≤ 2*tol p := by
  have he := A.prior_cube call (by decide : 0 < 2) (free_cover call) H.regular hj hx hi hm g hg
  have ht := H.normalize_cube call _ (product_cap X hg)
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht he)

end LiftLaw
end DN
end FourTerm
