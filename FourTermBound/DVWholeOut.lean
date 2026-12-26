module

public import FourTermBound.DVWholeIn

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

def subgroup (R : Matrix α ι ℤ) := R.mulVecLin.toAddMonoidHom.range
abbrev Deck (R : Matrix α ι ℤ) (γ : Type) :=
  {z : α × γ → ℤ // ∀ i, take z i ∈ subgroup R}

def identify (e : α ↪ ι) (R : Matrix α ι ℤ) (γ : Type) [DecidableEq γ] [Fintype γ] :
    ↥(lattice (wide γ (left e R)) (wide γ (right e R))) ≃ Deck R γ where
  toFun z := ⟨z.val,by rw [subgroup,← image_eq e]; exact Block.mem.mp z.property⟩
  invFun z := ⟨z.val,by rw [Block.mem,image_eq]; exact z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def transform (R : Matrix α ι ℤ) (x : ι × γ → ℝ) := (real (wide γ R)).mulVec x

def outer (R : Matrix α ι ℤ) (M : Matrix γ γ ℝ) (g : γ → (α → ℝ) → ℝ)
    (X : σ → ι × γ → ℝ) (W : σ → ℝ≥0∞) (v : ι × γ → ℝ) :=
  ((subgroup R).index:ℝ≥0∞)^Fintype.card γ *
    ∑' s, W s * ∑' z : Deck R γ, ENNReal.ofReal (entry M g (transform R (v+X s)) z.val)

omit [DecidableEq α] in
lemma transform_eq (e : α ↪ ι) (R : Matrix α ι ℤ) (x : ι × γ → ℝ) :
    mapOut (wide γ (left e R)) (wide γ (right e R)) (upper e x) (lower e x) =
      transform R x :=
  Block.ext fun i => (projected e R x i).trans (take_real R x i).symm

lemma result_eq (M : Matrix γ γ ℝ) (e : α ↪ ι) (R : Matrix α ι ℤ)
    {g : γ → (α → ℝ) → ℝ} (hg : ∀ i, picked e R (f i) = g i)
    (x : ι × γ → ℝ) (z : α × γ → ℤ) :
    Block.result (left e R) (right e R) M (upper e x) (lower e x) (part e f) (lift z) =
      entry M g (transform R x) z := by
  unfold Block.result entry
  rw [transform_eq]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← hg i]
  rfl

omit [Countable σ] in
lemma fiber_eq (M : Matrix γ γ ℝ) (e : α ↪ ι) (R : Matrix α ι ℤ)
    {g : γ → (α → ℝ) → ℝ} (hg : ∀ i, picked e R (f i) = g i)
    (X : σ → ι × γ → ℝ) (W : σ → ℝ≥0∞) (v : ι × γ → ℝ) :
    Block.fiber (left e R) (right e R) M (fun s => upper e (v+X s)) (fun s => lower e (v+X s))
      (part e f) W 0 = outer R M g X W v := by
  unfold Block.fiber outer
  rw [image_eq]
  refine congrArg (_ * ·) (tsum_congr fun s => congrArg (W s * ·) ?_)
  rw [← (identify e R γ).tsum_eq]
  exact tsum_congr fun z => by rw [zero_add,result_eq M e R hg]; rfl

end Whole
end FiberSum.Split
end FourTerm
