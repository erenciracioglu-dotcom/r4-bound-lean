module

public import FourTermBound.DVWholeBlock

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

def entry (M : Matrix γ γ ℝ) (f : γ → (ι → ℝ) → ℝ)
    (x : ι × γ → ℝ) (b : ι × γ → ℤ) :=
  |M.det|^Fintype.card ι * ∏ i, f i (take (action M (lift b)+x) i)

def total (M : Matrix γ γ ℝ) (f : γ → (ι → ℝ) → ℝ)
    (X : σ → ι × γ → ℝ) (W : σ → ℝ≥0∞) (v : ι × γ → ℝ) :=
  ∑' s, W s * ∑' b, ENNReal.ofReal (entry M f (v+X s) b)

def part (e : α ↪ ι) (f : γ → (ι → ℝ) → ℝ) (i : γ) := divideAt e (f i)

omit [DecidableEq α] in
lemma splitting (e : α ↪ ι) (M : Matrix γ γ ℝ) (f : γ → (ι → ℝ) → ℝ)
    (x : ι × γ → ℝ) (b : ι × γ → ℤ) (v : α × γ → ℝ) (t : Free e × γ → ℝ) :
    ENNReal.ofReal (entry M f (action M (piece e v t)+x) b) =
      Block.packed M (upper e x) (lower e x) (part e f)
        (v + lift (upper e b)) (t+lift (lower e b)) := by
  let y := action M (lift b)+(action M (piece e v t)+x)
  have hu : upper e y = action M (v+lift (upper e b)) + upper e x := by
    unfold y
    rw [act_add,add_comm (action M v),add_assoc]
    have he : v = upper e (piece e v t) := (up_piece e v t).symm
    conv_rhs => arg 2; arg 1; rw [he]
    rfl
  have hl : lower e y = action M (t+lift (lower e b)) + lower e x := by
    unfold y
    rw [act_add,add_comm (action M t),add_assoc]
    have he : t = lower e (piece e v t) := (down_piece e v t).symm
    conv_rhs => arg 2; arg 1; rw [he]
    rfl
  unfold entry Block.packed bundle Block.residual
  rw [lengths e,← hu,← hl]
  congr 2
  apply prod_congr rfl
  intro i _
  exact congrArg (f i) (unsplit_back e (take y i)).symm

end Whole
end FiberSum.Split
end FourTerm
