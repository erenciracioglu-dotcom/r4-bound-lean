module

public import FourTermBound.DVWholeOut

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory Cover Cover.Block
open scoped ENNReal

namespace Whole
variable {α ι γ σ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype γ]
  [DecidableEq γ] [Countable σ] {e : α ↪ ι} {R : Matrix α ι ℤ}
  {M : Matrix γ γ ℝ} {f : γ → (ι → ℝ) → ℝ}

variable {X : σ → ι × γ → ℝ} {W : σ → ℝ≥0∞}

variable {r : Finset (Free e × γ → ℤ)} {g : γ → (α → ℝ) → ℝ}

def move (e : α ↪ ι) (R : Matrix α ι ℤ) (M : Matrix γ γ ℝ) (q : Free e × γ → ℝ) :=
  action M (piece e (correction (wide γ (left e R)) (wide γ (right e R)) q) q)

omit [DecidableEq α] [Fintype ι] [Fintype γ] [DecidableEq γ] in
lemma piece_cont (e : α ↪ ι) :
    Continuous (Function.uncurry (piece (γ:=γ) e)) := by
  apply continuous_pi
  intro p
  exact (continuous_apply p.1).comp ((unsplit_cont e).comp
    (((continuous_take p.2).comp continuous_fst).prodMk
      ((continuous_take p.2).comp continuous_snd)))

lemma move_cont (e : α ↪ ι) (R : Matrix α ι ℤ) (M : Matrix γ γ ℝ) :
    Continuous (move e R M) :=
  (act_cont M).comp ((piece_cont e).comp ((correction_cont _ _).prodMk continuous_id))

lemma move_fixed (h : (left e R).det ≠ 0) (M : Matrix γ γ ℝ) (q : Free e × γ → ℝ)
    (i : γ) : (real R).mulVec (take (move e R M q) i) = 0 := by
  unfold move
  have he := transform_eq (γ:=γ) e R
  unfold transform at he
  rw [commute,← he,up_piece,down_piece,correct (invert γ h)]
  simp [action,take,funext_iff]

omit [DecidableEq α] [Countable σ] in
theorem to_sheets (e : α ↪ ι) (M : Matrix γ γ ℝ) (f : γ → (ι → ℝ) → ℝ)
    (X : σ → ι × γ → ℝ) (W : σ → ℝ≥0∞)
    (v : ι × γ → ℝ) (a : α × γ → ℝ) (t : Free e × γ → ℝ) :
    total M f X W (v+action M (piece e a t)) =
      sheets M (fun s => upper e (v+X s)) (fun s => lower e (v+X s)) (part e f) W a t := by
  unfold total sheets wrap
  refine tsum_congr fun s => congrArg (W s * ·) ?_
  rw [← (breakUp (γ:=γ) e).tsum_eq]
  rw [add_comm v,add_assoc]
  exact tsum_congr fun b => splitting e M f (v+X s) b a t

end Whole
end FiberSum.Split
end FourTerm
