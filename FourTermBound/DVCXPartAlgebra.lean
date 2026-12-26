module

public import FourTermBound.DVCXLinePoly

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory
namespace CX
variable {m n : ℕ} {C u : ℝ} {i : Fin m} {f g : Vec m → ℝ}

lemma part_sum {ι : Type} [Fintype ι] {F : ι → Vec m → ℝ}
    (h : ∀ j, ContDiff ℝ 1 (F j)) (i : Fin m) (x : Vec m) :
    partD i (fun y => ∑ j, F j y) x = ∑ j, partD i (F j) x :=
  (part_zero (ContDiff.sum fun j _ => h j) i x).unique
    (HasDerivAt.fun_sum (fun j _ => part_zero (h j) i x))

lemma part_add (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin m) (x : Vec m) :
    partD i (fun y => f y + g y) x = partD i f x + partD i g x :=
  (part_zero (hf.add hg) i x).unique ((part_zero hf i x).add (part_zero hg i x))

lemma part_sub (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin m) (x : Vec m) :
    partD i (fun y => f y - g y) x = partD i f x - partD i g x :=
  (part_zero (hf.sub hg) i x).unique ((part_zero hf i x).sub (part_zero hg i x))

lemma part_div_const (hf : ContDiff ℝ 1 f) (r : ℝ) (i : Fin m) (x : Vec m) :
    partD i (fun y => f y / r) x = partD i f x / r :=
  (part_zero (hf.div_const r) i x).unique ((part_zero hf i x).div_const r)

lemma part_const (r : ℝ) (i : Fin m) (x : Vec m) :
    partD i (fun _ => r) x = 0 :=
  (part_zero contDiff_const i x).unique (hasDerivAt_const _ _)

lemma part_scale (hf : ContDiff ℝ 1 f) (r : ℝ) (i : Fin m) (x : Vec m) :
    partD i (fun y => r * f y) x = r * partD i f x :=
  (part_zero (contDiff_const.mul hf) i x).unique ((part_zero hf i x).const_mul r)

lemma part_coord (j i : Fin m) (x : Vec m) :
    partD i (fun y => y j) x = basis i j := by
  have h := ((hasDerivAt_id' (0:ℝ)).mul_const (basis i j)).const_add (x j)
  rw [one_mul] at h
  exact (part_zero (LinePoly.coord j).1 i x).unique h

end CX
end FourTerm
