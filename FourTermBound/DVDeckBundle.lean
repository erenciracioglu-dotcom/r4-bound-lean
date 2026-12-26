module

public import FourTermBound.DVDeckMix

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

def residual (M : Matrix γ γ ℝ) (v x : α × γ → ℝ) (i : γ) :=
  take (action M v+x) i

def bundle (M : Matrix γ γ ℝ) (x : α × γ → ℝ) (u : β × γ → ℝ)
    (f : γ → (α → ℝ) → (β → ℝ) → ℝ) (v : α × γ → ℝ) (t : β × γ → ℝ) :=
  ∏ i, f i (residual M v x i) (residual M t u i)

omit [DecidableEq α] in
lemma out_residual (A : Matrix α α ℤ) (B : Matrix α β ℤ) (M : Matrix γ γ ℝ)
    (x v : α × γ → ℝ) (u t : β × γ → ℝ) (i : γ) :
    mapOut A B (residual M v x i) (residual M t u i) =
      residual M (mapOut (wide γ A) (wide γ B) v t)
        (mapOut (wide γ A) (wide γ B) x u) i := by
  simp only [residual,take_add,mapOut_add,out_act]
  simp only [mapOut,take_add,take_real]

omit [Fintype α] [DecidableEq α] [DecidableEq γ] in
lemma residual_cont (M : Matrix γ γ ℝ) (x : α × γ → ℝ) (i : γ) :
    Continuous (fun v => residual M v x i) := by
  unfold residual take action
  apply continuous_pi
  intro k
  simp only [Pi.add_apply]
  fun_prop

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq γ] in
lemma bundle_cont (M : Matrix γ γ ℝ) (x : α × γ → ℝ) (u : β × γ → ℝ)
    (hf : ∀ i, Continuous (Function.uncurry (f i))) :
    Continuous (Function.uncurry (bundle M x u f)) := by
  apply continuous_finsetProd
  intro i _
  exact (hf i).comp (((residual_cont M x i).comp continuous_fst).prodMk
    ((residual_cont M u i).comp continuous_snd))

lemma invert (γ : Type) [Fintype γ] [DecidableEq γ] (hA : A.det ≠ 0) :
    (wide γ A).det ≠ 0 := by
  rw [det]
  exact pow_ne_zero _ hA

lemma out_solved (hA : A.det ≠ 0) (B : Matrix α β ℤ) (y : α → ℝ) (t : β → ℝ) :
    mapOut A B (solve (real A) (real B) y t) t = y := by
  rw [mapOut,solve,mulVec_mulVec,mul_nonsing_inv _ (invertible hA),one_mulVec,sub_add_cancel]

lemma bundled_plane (hA : A.det ≠ 0) (B : Matrix α β ℤ) (M : Matrix γ γ ℝ)
    (x : α × γ → ℝ) (u : β × γ → ℝ) (f : γ → (α → ℝ) → (β → ℝ) → ℝ)
    (y : α × γ → ℝ) (t : β × γ → ℝ) :
    plane (wide γ A) (wide γ B) (bundle M x u f) y t =
      ∏ i, plane A B (f i)
        (residual M y (mapOut (wide γ A) (wide γ B) x u) i) (residual M t u i) := by
  unfold plane bundle
  refine prod_congr rfl fun i _ => ?_
  congr 1
  symm
  exact solve_unique hA (by rw [out_residual,out_solved (invert γ hA)])

end Block
end Cover
end FiberSum
end FourTerm
