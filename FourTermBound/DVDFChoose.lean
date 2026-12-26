module

public import FourTermBound.DVDFPartition
public import FourTermBound.DVDFPrecision

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DF.Mesh
variable {I : Box} {g h j t x y : ℕ} {a b : ℝ}

variable {X Y : Pt I.n} {V : Progressions I.n}


lemma scale (hb : 100 ≤ b) : 3*(1200*b) ≤ b^22 := by
  linarith only [hb,Fourier.power_step hb (by decide : 1 < 2),
    Fourier.power_step hb (by decide : 2 < 22)]

lemma width (hb : 100 ≤ b) (hl : I.Long (b^22)) (i : Fin I.n) :
    2*(DI.grain (1200*b) (I.H i):ℝ) ≤ exp (-(500*b))*I.H i := by
  have ht := DI.grain_le (b:=1200*b) (by linarith only [hb]) ((scale hb).trans (hl i)) (I.pos i)
  have hh : 4*exp (-(1200*b/2)) ≤ exp (-(500*b)) := by
    apply (mul_le_mul_of_nonneg_right (show 4 ≤ exp b by
      linarith only [add_one_le_exp b,hb]) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hb]
  linarith only [ht,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (I.H i))]

def choose (hb : 100 ≤ b) (hl : I.Long (b^22)) : Partition I b where
  step i := DI.grain (1200*b) (I.H i)
  pos i := DI.grain_pos _ (I.pos i)
  le i := by
    have ht := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (I.H i))
      (show exp (-(500*b)) ≤ 1 from exp_le_one_iff.mpr (by linarith only [hb]))
    exact Nat.cast_le (α:=ℝ) |>.mp (by
      linarith only [width hb hl i,ht,Nat.cast_nonneg (α:=ℝ) (I.H i)])
  small := width hb hl
  large i := (mul_le_mul_of_nonneg_left (exp_monotone (by linarith only [hb]))
    (Nat.cast_nonneg _)).trans (DI.grain_ge (1200*b) (I.H i))

end DF.Mesh
end FourTerm
