module

public import FourTermBound.DVDFShell
public import FourTermBound.DVDFWithin

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Paths
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r : ℝ}
  {L : Finset (Pt n)} {f g : Pt n → ℝ} {x y : Pt n}
  {T : Finset (Pt m)} {z w : Pt m} {V W : Slopes n m}
  {R H : Finset (Slopes n m)} {U : Fin n → ℕ}


def localEnergy (R : Finset (Slopes n m)) (f : Pt n → ℝ) (z : Pt m) (x : Pt n) :=
  atSlope R (fun v => (f v)^2) z x

def error (R H : Finset (Slopes n m)) (f : Pt n → ℝ) (z : Pt m) (x : Pt n) :=
  edge R H * (2*(f x)^2 + localEnergy (R \ H) f z x)

lemma energy_nn (L : Finset (Pt n)) (f : Pt n → ℝ) : 0 ≤ energy L f :=
  avg.nonneg fun _ _ => sq_nonneg _

lemma local_nn (R : Finset (Slopes n m)) (f : Pt n → ℝ) (z : Pt m) (x : Pt n) :
    0 ≤ localEnergy R f z x := avg.nonneg fun _ _ => sq_nonneg _

lemma prod_abs (a b : ℝ) : |a| * |b| ≤ a^2+b^2 := by
  linarith only [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b,sq_nonneg a,sq_nonneg b]

lemma average_abs (a : ℝ) (R : Finset (Slopes n m)) (f : Pt n → ℝ) (z : Pt m) (x : Pt n) :
    |a| * atSlope R (fun v => |f v|) z x ≤ a^2+localEnergy R f z x := by
  rcases R.eq_empty_or_nonempty with h|h
  · simp only [h,localEnergy,atSlope,avg,sum_empty,zero_div,mul_zero,add_zero]
    exact sq_nonneg _
  rw [atSlope,← avg.mul,← avg.const h (a^2),localEnergy,atSlope,← avg.add]
  exact avg.mono fun _ _ => prod_abs _ _

lemma major (R : Finset (Slopes n m)) (f : Pt n → ℝ) (z : Pt m) (x : Pt n) :
    |atSlope R f z x| ≤ 1+localEnergy R f z x := by
  have hh := average_abs 1 R f z x
  rw [abs_one,one_mul,one_pow] at hh
  exact (avg.abs_le_avg _ _).trans hh

lemma Move.product (h : Move R H z x y) (hs : H ⊆ R) (f : Pt n → ℝ) :
    f x*(atSlope R f z x-atSlope R f z y) ≤ error R H f z x + error R H f z y := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (h.change hs f) (abs_nonneg _)).trans
  rw [error,error,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ edge R H by unfold edge; positivity)
  linarith only [average_abs (f x) (R \ H) f z x,average_abs (f x) (R \ H) f z y,
    sq_nonneg (f y)]

lemma Off.local_bound (h : Off L f) (R : Finset (Slopes n m)) (z : Pt m) :
    avg L (localEnergy R f z) ≤ energy L f := by
  unfold localEnergy atSlope
  rw [avg.commute]
  rcases R.eq_empty_or_nonempty with hx|hx
  · simp only [hx,avg,sum_empty,zero_div]
    exact energy_nn _ _
  exact avg.bound hx fun _ _ => h.shift _

lemma Off.edge_loss (h : Off L f) (R H : Finset (Slopes n m)) (z : Pt m) :
    avg L (error R H f z) ≤ edge R H * (3*energy L f) := by
  unfold error
  rw [avg.mul,avg.add,avg.mul]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ edge R H by unfold edge; positivity)
  have he := h.local_bound (R \ H) z
  unfold energy at *
  linarith only [he]

end DF.Paths
end FourTerm
