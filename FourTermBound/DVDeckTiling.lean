module

public import FourTermBound.DVDeckTiles
public import FourTermBound.DVDeckSum

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

namespace Cover
open MeasureTheory
open scoped ENNReal
variable {s : Finset (β → ℤ)} {w : α → ℤ}

variable {v : α → ℝ} {u t : β → ℝ} {F : (α → ℝ) → (β → ℝ) → ℝ≥0∞}

def integral (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (F : (α → ℝ) → (β → ℝ) → ℝ≥0∞) (y : α → ℝ) :=
  ∫⁻ t, sectionAt A B F y t

def aggregate (A : Matrix α α ℤ) (B : Matrix α β ℤ) (s : Finset (β → ℤ))
    (F : (α → ℝ) → (β → ℝ) → ℝ≥0∞) (v : α → ℝ) (t : β → ℝ) :=
  ∫⁻ u in cube β, ∑' r : ↥s, shift A B F v t (u+lift r.val)

lemma section_meas (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (hF : Measurable (Function.uncurry F)) (y : α → ℝ) :
    Measurable (sectionAt A B F y) := by
  have hc : Continuous (solve (real A) (real B) y) :=
    continuous_const.matrix_mulVec (continuous_const.sub (continuous_const.matrix_mulVec continuous_id))
  exact hF.comp (hc.measurable.prodMk measurable_id)

/-- Decompose the periodized kernel integral over the cover into
ordinary real fibers with one output translate for each lattice point. -/
theorem tile (hA : A.det ≠ 0) (hs : Representatives A B s) (hF : Measurable (Function.uncurry F))
    (v : α → ℝ) (t : β → ℝ) :
    aggregate A B s F v t =
      ∑' z : ↥(lattice A B), integral A B F (mapOut A B v t+lift z.val) := by
  let g := fun (z : ↥(lattice A B)) => sectionAt A B F (mapOut A B v t+lift z.val)
  let f := fun (r : ↥(lattice A B) × (β → ℤ)) (u : β → ℝ) => g r.1 (t+u+lift r.2)
  have he (u : β → ℝ) :
      ∑' r : ↥s, shift A B F v t (u+lift r.val) = ∑' r, f r u := by
    rw [unfold_sum hA hs,← tsum_prod]
  have hm (r) : AEMeasurable (f r) (volume.restrict (cube β)) :=
    ((section_meas A B hF _).comp
      ((measurable_const.add measurable_id).add measurable_const)).aemeasurable
  unfold aggregate
  simp_rw [he]
  rw [lintegral_tsum hm]
  have ht := tsum_prod (f:=fun z k => ∫⁻ u in cube β, g z (t+u+lift k))
  apply ht.trans
  exact tsum_congr fun _ => tiling _ _

end Cover
end FiberSum
end FourTerm
