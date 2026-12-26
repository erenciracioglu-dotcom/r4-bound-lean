module

public import FourTermBound.DVFiberIntegral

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

variable {E : α → ℝ} {D : β → ℝ} {Y a δ : ℝ} {w : α → ℤ}
  {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}

variable {M : Matrix α α ℝ} {N N' : Matrix α β ℝ} {y y' : α → ℝ} {t t' : β → ℝ}

open MeasureTheory
variable {F : (β → ℝ) → ℝ}

def Normalized (g : β → ℝ → ℝ) := ∀ i, (∫ x : ℝ, g i x) = 1

omit [Fintype β] in
lemma Shape.cont (hg : Shape g a) (i : β) : Continuous (g i) := by
  have h : LipschitzWith ⟨exp a,(exp_pos a).le⟩ (g i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact hg.lip i x y
  exact h.continuous

lemma Shape.prod_cont (hg : Shape g a) : Continuous (density g) :=
  continuous_finsetProd (f:=fun (i : β) (t : β → ℝ) => g i (t i)) univ
    fun i _ => (hg.cont i).comp' (continuous_apply (A:=fun _ : β => ℝ) i)

lemma Shape.support (hg : Shape g a) (t : β → ℝ) (ht : density g t ≠ 0) (i : β) :
    |t i| ≤ 3 := by
  by_contra! he
  exact ht (prod_eq_zero (mem_univ i) (hg.vanish i (t i) he))

lemma Shape.compact (hg : Shape g a) : HasCompactSupport (density g) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=fun _ : β => (-3:ℝ)) (b:=fun _ => (3:ℝ)))
  intro t ht
  exact ⟨fun i => (abs_le.mp (hg.support t ht i)).1,fun i => (abs_le.mp (hg.support t ht i)).2⟩

lemma Shape.int (hg : Shape g a) : Integrable (density g) :=
  hg.prod_cont.integrable_of_hasCompactSupport hg.compact

lemma Normalized.total (hn : Normalized g) : (∫ t, density g t) = 1 := by
  unfold density
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _ : β => ℝ) g]
  simp [hn _]

lemma kernel_cont (hf : Shape f a) (M : Matrix α α ℝ) (N : Matrix α β ℝ) (y : α → ℝ) :
    Continuous (kernel M N f y) := by
  have hs : Continuous (solve M N y) :=
    continuous_const.matrix_mulVec (continuous_const.sub (continuous_const.matrix_mulVec continuous_id))
  exact (hf.prod_cont.comp' hs).div_const _

lemma integrand_int (hf : Shape f a) (hg : Shape g a)
    (M : Matrix α α ℝ) (N : Matrix α β ℝ) (y : α → ℝ) :
    Integrable (integrand M N f g y) :=
  (hg.prod_cont.mul (kernel_cont hf M N y)).integrable_of_hasCompactSupport
    (hg.compact.mul_right)

def output (M : Matrix α α ℝ) (N : Matrix α β ℝ)
    (f : α → ℝ → ℝ) (g : β → ℝ → ℝ) (y : α → ℝ) := ∫ t, integrand M N f g y t

lemma Shape.weigh (hg : Shape g a) (hn : Normalized g)
    (he : ∀ t, (∀ i, |t i| ≤ 3) → |F t| ≤ δ) : |∫ t, density g t * F t| ≤ δ := by
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (hg.int.mul_const δ) _).trans
  · rw [integral_mul_const,hn.total,one_mul]
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (show 0 ≤ density g t from prod_nonneg fun i _ => hg.nonneg i _)]
  by_cases ht : density g t = 0
  · simp [ht]
  exact mul_le_mul_of_nonneg_left (he _ (hg.support _ ht)) (prod_nonneg fun i _ => hg.nonneg i _)

end FiberSum
end FourTerm
