module

public import FourTermBound.DVIntegral

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Fejer
open Grid Fourier Integral DJ
open scoped ComplexConjugate
variable {k d : ℕ} {F : Test d k} {b r : ℝ}

variable {x y : Vec d} {u : Pt k}

def raw (F : Test d k) (u : Pt k) (x : Vec d) (z : Vec k) := character u z * F.F x (-z)
def coef (F : Test d k) (u : Pt k) (x : Vec d) := take (raw F u x)

lemma raw_cap (F : Test d k) (u : Pt k) (x : Vec d) (z : Vec k) : ‖raw F u x z‖ ≤ 1 := by
  rw [raw,character,norm_mul,wave.norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (F.cap _ _).1]
  exact (F.cap _ _).2

lemma raw_bounded (F : Test d k) (u : Pt k) (x : Vec d) : finite (raw F u x) :=
  ⟨1,raw_cap F u x⟩

lemma covariance (F : Test d k) (u : Pt k) (x : Vec d) (p : Pt d) :
    coef F u (x+asReal p) = coef F u x * wave (-rowValue u (F.G.cross x (asReal p))) := by
  let w := F.G.cross x (asReal p)
  have he (z : Vec k) : raw F u (x+asReal p) (z+(-w)) =
      raw F u x z * wave (-rowValue u w) := by
    have hi : F.F (x+asReal p) (-(z+(-w))) = F.F x (-z) := by
      rw [show -(z+(-w)) = -z+w by abel]
      simpa only [asReal_zero,add_zero] using F.invariant x (-z) p 0
    rw [raw,hi,raw,character,character,char_add,wave.add,mul_right_comm]
    simp only [rowValue,Pi.neg_apply,mul_neg,sum_neg_distrib]
  rw [coef,coef,← translate (raw_bounded F u _) (-w),← Integral.mul_right _ (raw_bounded F u _)]
  exact congrArg take (funext he)

lemma horizontal (h : Data F b) (hr : 0 ≤ r) (hx : Bounded x 3) (hy : Bounded y 3)
    (hd : Bounded (x-y) r) (z : Vec k) : |F.F x z - F.F y z| ≤ exp b * r := by
  obtain ⟨v,hv⟩ := floor_reduce z
  have hv' : Bounded (z+asReal v) 10 := fun i => (hv i).trans (by norm_num)
  have he (t : Vec d) : F.F t z = F.F t (z+asReal v) := by
    symm
    apply F.periodic
    exact fun i => ⟨v i,add_sub_cancel_left _ _⟩
  rw [he x,he y]
  apply h.lip _ _ _ _ _ hr (fun i => (hx i).trans (by norm_num))
    (fun i => (hy i).trans (by norm_num)) hv' hv' hd
  intro i
  simpa using hr

lemma weighted (h : Data F b) (hu : smallRow u (exp (b^5))) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    Mode F b u (fun x => (w:ℂ)*coef F u x) := by
  have hn : ‖(w:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]; exact hw'
  refine ⟨hu,fun x => ?_,fun x p => ?_,fun x y r hr hx hy hd => ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans (Integral.cap (raw_cap _ _ _))
  · rw [covariance,mul_assoc]
  · rw [← mul_sub,norm_mul]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hn)
    rw [coef,coef,← Integral.sub (raw_bounded _ _ _) (raw_bounded _ _ _)]
    apply Integral.cap
    intro z
    rw [raw,raw,← mul_sub,norm_mul,character,wave.norm,one_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact horizontal h hr hx hy hd _

def integrand (F : Test d k) (x : Vec d) (z : Vec k) (u : Pt k) (y : Vec k) :=
  character u y * (F.F x (z-y):ℂ)

lemma int_bounded (F : Test d k) (x : Vec d) (z : Vec k) (u : Pt k) :
    finite (integrand F x z u) := by
  refine ⟨1,fun y => ?_⟩
  rw [integrand,character,norm_mul,wave.norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (F.cap _ _).1]
  exact (F.cap _ _).2

lemma convolution (F : Test d k) (x : Vec d) (z : Vec k) (u : Pt k) :
    take (integrand F x z u) = coef F u x * character u z := by
  rw [coef,← translate (int_bounded _ _ _ _) z,← Integral.mul_right _ (raw_bounded _ _ _)]
  apply congrArg take
  funext y
  rw [integrand,character,char_add,wave.add,show z-(y+z) = -y by abel,raw,character,character,
    mul_right_comm]

end Fejer
end FourTerm
