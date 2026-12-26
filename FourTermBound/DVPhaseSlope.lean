module

public import FourTermBound.DVAxisMove

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open Pack
variable (R : Blocks n a l) (U : Progressions n)

lemma mixed_change (i h : Fin a) (j : Fin l) (s : Pt n) :
    (output R U (axis (R.y i j)+s) - output R U (axis (R.y i j))) h -
    (output R U (0+s) - output R U 0) h =
    if h = i then (U.step:ℤ)^2*s (R.x i j) else 0 := by
  have he := y_output R U i h j 0
  rw [zero_add] at he
  rw [Pi.sub_apply,Pi.sub_apply,zero_add,add_comm (axis _),y_output,he]
  unfold Progressions.point
  simp only [Pi.zero_apply]
  split <;> ring

def response (U : Progressions n) (g : Orbit n d k) (F : Test d k)
    (s : Pt n) (p : Pt d) (h : Fin n) :=
  let f := orbitStep F (U.reindex g) s p
  f (axis h) - f 0

lemma slope_y (g : Orbit n d k) (F : Test d k) (u : Pt k) (ν : Vec a)
    (s : Pt n) (p : Pt d) (i : Fin a) (j : Fin l) :
    slope (phase R U g F u ν s p) (R.y i j) =
      rowValue u (response U g F s p (R.y i j)) +
      (U.step:ℝ)^2 * ν i * s (R.x i j) := by
  rw [Pack.slope,phase,phase,add_sub_add_comm]
  simp only [response,char_sub]
  congr 1
  rw [rowValue,rowValue,← sum_sub_distrib]
  have e (h : Fin a) :
      (((output R U (axis (R.y i j)+s)-output R U (axis (R.y i j))) h:ℝ) * ν h -
      ((output R U (0+s)-output R U 0) h:ℝ) * ν h) =
      if h = i then (U.step:ℝ)^2 * ν i * s (R.x i j) else 0 := by
    rw [← sub_mul,← Int.cast_sub,mixed_change]
    split
    next he =>
      subst h
      push_cast
      ring
    · simp
  simp_rw [e]
  simp

lemma phase_r (g : Orbit n d k) (F : Test d k) (u : Pt k) (ν : Vec a)
    (m : ℤ) (p : Pt d) (i : Fin a) (x : Pt n) :
    phase R U g F u ν (m • axis (R.r i)) p x =
      rowValue u (orbitStep F (U.reindex g) (m • axis (R.r i)) p x) + U.step*m*ν i := by
  rw [phase]
  congr 1
  simp only [rowValue,Pi.sub_apply,r_output,add_sub_cancel_left]
  simp [ite_mul]

end DJ
end FourTerm
