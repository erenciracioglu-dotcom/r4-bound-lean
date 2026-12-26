module

public import FourTermBound.DVCXRatio

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory Filter
namespace CX
variable {m n : ℕ} {C u : ℝ} {i : Fin m} {f g : Vec m → ℝ}


theorem parts (hf : Ratio f n) (hc : ∀ x, |f x| ≤ C)
    (hg : ContDiff ℝ 1 g) (hb : ∀ x, |g x| ≤ 1) (i : Fin m) :
    |∫ x, f x * partD i g x ∂cubeLaw m| ≤ 2*C + 2*C*2^(n+n) := by
  have hs := hf.smooth
  have he : (fun x => f x * partD i g x) =
      fun x => partD i (fun y => f y * g y) x - partD i f x * g x := by
    ext x
    rw [part_mul hs hg]
    ring
  rw [he,integral_sub (cube_int (part_cont (hs.mul hg) i))
    (cube_int (f:=fun x => partD i f x*g x) ((part_cont hs i).mul hg.continuous))]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply part_integral (hs.mul hg)
    intro x
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb x)).trans (hc x)
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (hf.control.cube hs hc i)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (cube_int (part_cont hs i).abs)
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

theorem parts_sum {v : Fin m → Vec m → ℝ} (hv : ∀ i, Ratio (v i) n)
    (hc : ∀ i x, |v i x| ≤ C) (hg : ContDiff ℝ 1 g) (hb : ∀ x, |g x| ≤ 1) :
    |∫ x, ∑ i, v i x * partD i g x ∂cubeLaw m| ≤ m * (2*C + 2*C*2^(n+n)) := by
  rw [integral_finsetSum _ (fun i _ => cube_int (f:=fun x => v i x*partD i g x) ((hv i).smooth.continuous.mul (part_cont hg i)))]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => parts (hv i) (hc i) hg hb i)

end CX
end FourTerm
