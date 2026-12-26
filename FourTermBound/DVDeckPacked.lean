module

public import FourTermBound.DVDeckValue
public import FourTermBound.DVDeckCompact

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

namespace Block
variable {γ : Type} [Fintype γ] [DecidableEq γ]

variable {M : Matrix γ γ ℝ} {v : α × γ → ℝ} {t : β × γ → ℝ}

variable {f : γ → (α → ℝ) → (β → ℝ) → ℝ}

def packed (M : Matrix γ γ ℝ) (x : α × γ → ℝ) (u : β × γ → ℝ)
    (f : γ → (α → ℝ) → (β → ℝ) → ℝ) (v : α × γ → ℝ) (t : β × γ → ℝ) :=
  ENNReal.ofReal (|M.det|^(Fintype.card α+Fintype.card β) * bundle M x u f v t)

def result (A : Matrix α α ℤ) (B : Matrix α β ℤ) (M : Matrix γ γ ℝ)
    (x : α × γ → ℝ) (u : β × γ → ℝ)
    (f : γ → (α → ℝ) → (β → ℝ) → ℝ) (y : α × γ → ℝ) :=
  |M.det| ^ Fintype.card α *
    ∏ i, value A B (f i) (residual M y (mapOut (wide γ A) (wide γ B) x u) i)

omit [DecidableEq α] in
lemma packed_meas (M : Matrix γ γ ℝ) (x : α × γ → ℝ) (u : β × γ → ℝ)
    (hf : ∀ i, Continuous (Function.uncurry (f i))) :
    Measurable (Function.uncurry (packed M x u f)) :=
  (ENNReal.continuous_ofReal.comp
    (continuous_const.mul (bundle_cont M x u hf))).measurable

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq γ] in
lemma bundle_nn (M : Matrix γ γ ℝ) (x : α × γ → ℝ) (u : β × γ → ℝ)
    (hn : ∀ i v t, 0 ≤ f i v t) (v : α × γ → ℝ) (t : β × γ → ℝ) :
    0 ≤ bundle M x u f v t :=
  prod_nonneg fun i _ => hn i _ _

lemma pushed_packed (hA : A.det ≠ 0) (B : Matrix α β ℤ) (hM : M.det ≠ 0)
    (x : α × γ → ℝ) (u : β × γ → ℝ) (hf : ∀ i, Continuous (Function.uncurry (f i)))
    (hk : ∀ i, HasCompactSupport (Function.uncurry (f i)))
    (hn : ∀ i v t, 0 ≤ f i v t) (y : α × γ → ℝ) :
    pushed (wide γ A) (wide γ B) (packed M x u f) y = ENNReal.ofReal (result A B M x u f y) := by
  let c := |M.det|^(Fintype.card α+Fintype.card β)
  have hc : 0 ≤ c := by unfold c; positivity
  have he : result A B M x u f y =
      c * value (wide γ A) (wide γ B) (bundle M x u f) y := by
    rw [bundle_value hA B hM x u hf]
    unfold result c
    rw [pow_add,mul_assoc,← mul_assoc (|M.det| ^ Fintype.card β),
      mul_inv_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr hM)),one_mul]
  rw [he,ENNReal.ofReal_mul hc,value_ofReal (invert γ hA) _
    (bundle_cont _ _ _ hf) (bundle_compact hM x u hk) (bundle_nn _ _ _ hn)]
  have hj := section_meas (wide γ A) (wide γ B)
    (F:=fun v t => ENNReal.ofReal (bundle M x u f v t))
    (ENNReal.continuous_ofReal.comp (bundle_cont _ _ _ hf)).measurable y
  simp only [pushed,integral,sectionAt,packed,show |M.det|^(Fintype.card α+Fintype.card β) = c from rfl,
    ENNReal.ofReal_mul hc]
  unfold sectionAt at hj
  rw [lintegral_const_mul _ hj,mul_left_comm]

end Block
end Cover
end FiberSum
end FourTerm
