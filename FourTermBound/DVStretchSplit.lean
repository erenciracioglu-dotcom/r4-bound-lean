module

public import FourTermBound.DVStretchIntegral
public import FourTermBound.DVDeckSwitch

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory Cover
open scoped ENNReal
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {e e' : α ↪ ι} {R : Matrix α ι ℤ}
  {g g' : (α → ℝ) → ℝ} {f : (ι → ℝ) → ℝ}

variable {d : ι → ℝ} {a : ℝ} {w : ι → ℝ → ℝ}

omit [Fintype ι] in
lemma nonsingular (hm : Minor (core e R d 1) a) : (left e R).det ≠ 0 := by
  by_contra he
  have hi := hm.det
  rw [core,rescale_det,he,Int.cast_zero,zero_mul,zero_div,abs_zero] at hi
  exact (exp_pos _).not_ge hi

abbrev standardFt (e : α ↪ ι) : Fintype (Free e) := inferInstance

theorem adjusted (ft : Fintype (Free e)) (hm : Minor (core e R d 1) a)
    (hd : ∀ i, 0 < d i) (hf : Shape (w ∘ e) a) (hg : Shape (w ∘ incl e) a) :
    picked e R (density (Stretch.adjust d w)) =
      @output α (Free e) _ _ ft (core e R d 1) (flank e R d 1) (w ∘ e) (w ∘ incl e) := by
  rw [show ft = standardFt e from Subsingleton.elim _ _]
  clear ft
  have he : divideAt e (density (Stretch.adjust d w)) =
      fun v t => density (Stretch.adjust (d ∘ e) (w ∘ e)) v *
        density (Stretch.adjust (d ∘ incl e) (w ∘ incl e)) t := by
    funext v t
    exact weight_real (w:=Stretch.adjust d w) e v t
  rw [picked,he]
  funext y
  exact Stretch.rescaled_value (nonsingular hm) (right e R)
    (E:=d ∘ e) (D:=d ∘ incl e) (fun i => hd (e i)) (fun i => hd (incl e i)) hf hg y

end FiberSum.Split
end FourTerm
