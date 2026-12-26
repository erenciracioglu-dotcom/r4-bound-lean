module

public import FourTermBound.DVSplitVolume
public import FourTermBound.DVQuadraticReal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory
variable {α ι : Type} [Fintype α] [Fintype ι] (e : α ↪ ι)
  {a : ℝ} {w : ι → ℝ → ℝ} {H : (α → ℝ) → ℝ}

theorem test (M : Matrix α ι ℝ) (hw : Shape w a) (hH : Continuous H) :
    (∫ u, density w u * H (M.mulVec u)) =
      ∫ t, density (w ∘ incl e) t * ∫ v, density (w ∘ e) v *
        H ((M.submatrix id e).mulVec v + (M.submatrix id (incl e)).mulVec t) := by
  have hc : Continuous (fun u => H (M.mulVec u)) :=
    hH.comp' (continuous_const.matrix_mulVec continuous_id)
  have hi : Integrable (fun u => density w u * H (M.mulVec u)) :=
    (hw.prod_cont.mul hc).integrable_of_hasCompactSupport hw.compact.mul_right
  rw [volume_split e _ hi]
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [mul_real,weight_real]
  ring

def ImageTest (M : Matrix α ι ℝ) (w : ι → ℝ → ℝ) (g : (α → ℝ) → ℝ) :=
  ∀ H : (α → ℝ) → ℝ, Continuous H →
    (∫ z, g z * H z) = ∫ u, density w u * H (M.mulVec u)

abbrev normalFree : Fintype (Free e) := inferInstance

theorem push [DecidableEq α] (ft : Fintype (Free e)) (R : Matrix α ι ℤ) (d : ι → ℝ) (Y : ℝ)
    (hm : Minor (core e R d Y) a) (hw : Shape w a) (hf : Shape (w ∘ e) a)
    (hg : Shape (w ∘ incl e) a) :
    ImageTest (rescale R d Y) w (@output α (Free e) _ _ ft (core e R d Y) (flank e R d Y) (w ∘ e) (w ∘ incl e)) := by
  have he : ft = normalFree e := Subsingleton.elim _ _
  rw [he]
  clear ft he
  intro H hH
  rw [test e _ hw hH]
  exact hm.push (N:=flank e R d Y) hf hg hH

end FiberSum.Split



open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open Matrix Cubes Cubes.Count FiberSum FiberSum.Split FiberSum.LinearMesh DM
variable {j : ℕ} {Y : ℝ}

namespace CoeffRow
variable (R : CoeffRow p n) {X X' : Table n j} {e : Moving j × Bool → Fin n}

variable {z z' : Pos j → ℝ} {r : ℝ}

namespace Valid
variable {R} (h : R.Valid e X b)
include h

theorem push :
    Split.ImageTest (FiberSum.rescale (quadratics X) (R.unit 1) 1) R.realBump (R.realLaw h.inj X) := by
  unfold realLaw
  exact Split.push (slot h.inj) inferInstance (quadratics X) (R.unit 1) 1 (h.minor one_pos)
    (w:=R.realBump) (R.shape h.high h.size id) (R.shape h.high h.size (slot h.inj))
    (R.shape h.high h.size (incl (slot h.inj)))

end Valid
end CoeffRow
end DN
end FourTerm
