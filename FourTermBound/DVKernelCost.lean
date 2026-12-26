module

public import FourTermBound.DVKernel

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

lemma near {x : Vec d} {z y : Vec k} (h : Data F b) (hr : 0 ≤ r)
    (hy : ∀ i, |residual (y i)| ≤ r) :
    |F.F x z - F.F x (z-y)| ≤ exp b * r := by
  let p := fun i => nearest (y i)
  have he : F.F x (z-y) = F.F x (z-y+asReal p) := by
    symm
    apply F.periodic
    exact fun i => ⟨p i,add_sub_cancel_left _ _⟩
  rw [he]
  apply h.vertical _ _ _ _ hr
  intro i
  simp only [Pi.add_apply,Pi.sub_apply,asReal,p]
  convert hy i using 2
  rw [residual]
  ring

def bound (I : Box) (b r : ℝ) (x : Vec I.n) : ℂ :=
  ((exp b*r:ℝ):ℂ)*K I.sites x + ((1/r^2:ℝ):ℂ) * ∑ i, (K (I.top i) x:ℂ)

lemma bound_finite (I : Box) (b r : ℝ) : finite (bound I b r) :=
  ((finite.const _).mul (bounded _)).add ((finite.const _).mul
    (finite.sum fun i _ => bounded (I.top i)))

lemma majorant {I : Box} {F : Test d I.n} (h : Data F b) (hr : 0 < r) (x : Vec d)
    (z y : Vec I.n) :
    ‖(K I.sites y:ℂ)*F.F x z - (K I.sites y:ℂ)*F.F x (z-y)‖ ≤ (bound I b r y).re := by
  rw [← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (nonneg _ _),bound,
    ← Complex.ofReal_sum,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_add,Complex.ofReal_re]
  have h₀ := nonneg I.sites y
  by_cases he : ∀ i, |residual (y i)| ≤ r
  · rw [mul_comm (exp b*r)]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (near h hr.le he) h₀)
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => nonneg _ _))
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hf : |F.F x z - F.F x (z-y)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(F.cap x z).1,(F.cap x z).2,
      (F.cap x (z-y)).1,(F.cap x (z-y)).2]
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) h₀)
  apply (mul_le_of_le_one_right h₀ hf).trans
  apply (off I i y hr hi.le).trans
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=fun j => K (I.top j) y)
    (fun _ _ => nonneg _ _) (mem_univ _)) (by positivity)

lemma bound_integral (I : Box) (b r : ℝ) :
    (take (bound I b r)).re =
      (exp b*r)*I.sites.card + 1/r^2 * ∑ i, ((I.top i).card:ℝ) := by
  unfold bound
  have h := finite.sum (s:=univ) (fun i _ => bounded (I.top i))
  rw [Integral.add ((finite.const _).mul (bounded _)) ((finite.const _).mul h),
    Integral.mul _ (bounded _), Integral.mul _ h,Integral.sum (fun i _ => bounded (I.top i))]
  simp_rw [mass]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_sum,← Complex.ofReal_mul,
    ← Complex.ofReal_add,Complex.ofReal_re]

lemma bound_avg {M : ℕ} (hp : 0 < M) (k : ℕ) (b r : ℝ) :
    (take (bound (cube k hp) b r)).re ≤
    (exp b*r + 1/r^2 * (k/M))*((points M k).card:ℝ) := by
  let I := cube k hp
  have h (i : Fin I.n) : ((I.top i).card:ℝ) ≤ (I.sites.card:ℝ)/M := by
    rw [le_div_iff₀ (by exact_mod_cast hp)]
    exact_mod_cast I.top_card i
  rw [bound_integral,add_mul]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun i _ => h i)
    (show 0 ≤ 1/r^2 by positivity)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  change 1/r^2*((k:ℝ)*((points M k).card/M)) ≤ _
  exact le_of_eq (by ring)

end Fejer
end FourTerm
