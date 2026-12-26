module

public import FourTermBound.DVDCCouple

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
  {q : ℕ} {c b u v t L : ℝ} {f g : α → ℝ}

variable {d : Bool}

variable [DecidableEq ι] {X Y : α → ι → ℝ}

lemma opposite_half (d : Bool) (x y : ι → ℝ) :
    av (fun s : ι → Bool =>
      half d (fun i => !s i) x * half d (fun i => !s i) y) =
        ∏ i, square d (x i) (y i) := by
  have hi : Function.Injective (fun s : ι → Bool => fun i => !s i) := by
    intro a b he
    funext i
    simpa using congrFun he i
  exact (av_inj hi (fun s => half d s x * half d s y)).trans (positive d _ _)

def energy (d : Bool) (X : α → ι → ℝ) :=
  av (fun x => av (fun y => ∏ i, square d (X x i) (X y i)))

omit [DecidableEq ι] in
lemma av_flip (f : α → β → ι → ℝ) :
    av (fun x => av (fun y => av (f x y))) =
      av (fun i => av (fun x => av (fun y => f x y i))) := by
  simp_rw [av_swap (f _)]
  rw [av_swap]

lemma av_square {σ : Type} [Fintype σ] (f : α → σ → ℝ) :
    av (fun s => (av (fun x => f x s))^2) =
      av (fun x => av (fun y => av (fun s => f x s * f y s))) := by
  rw [av_flip]
  exact av_congr fun s => av_squared _

lemma av_cross (d : Bool) (X : α → ι → ℝ) (Y : β → ι → ℝ) :
    av (fun x => av (fun y => ∏ i, coupled d (X x i) (Y y i))) =
      av (fun s => av (fun x => half d s (X x)) *
        av (fun y => half d (fun i => !s i) (Y y))) := by
  simp_rw [cross]
  rw [av_flip]
  simp only [av_mul,av_right]

theorem coupled_bound (d : Bool) (X : α → ι → ℝ) (Y : β → ι → ℝ) :
    av (fun x => av (fun y => ∏ i, coupled d (X x i) (Y y i))) ≤
      (energy d X + energy d Y)/2 := by
  let f (x : α) (s : ι → Bool) := half d s (X x)
  let g (y : β) (s : ι → Bool) := half d (fun i => !s i) (Y y)
  have he (s : ι → Bool) :
      2*(av (fun x => f x s)*av (fun y => g y s)) ≤
      (av (fun x => f x s))^2+(av (fun y => g y s))^2 := by
    linarith only [sq_nonneg (av (fun x => f x s)-av (fun y => g y s))]
  have hh := av_mono he
  rw [av_mul,av_add,av_square f,av_square g] at hh
  simp only [f,g,positive,opposite_half] at hh
  rw [av_cross,energy,energy]
  linarith only [hh]

end DC
end FourTerm
