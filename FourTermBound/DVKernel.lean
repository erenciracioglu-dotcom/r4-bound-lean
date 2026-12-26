module

public import FourTermBound.DVIntegral
public import FourTermBound.DVAligned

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

def polynomial (s : Finset (Pt k)) (x : Vec k) := ∑ i ∈ s, character i x
def K (s : Finset (Pt k)) (x : Vec k) : ℝ := ‖polynomial s x‖^2

lemma nonneg (s : Finset (Pt k)) (x : Vec k) : 0 ≤ K s x := sq_nonneg _

lemma expand (s : Finset (Pt k)) (x : Vec k) :
    (K s x:ℂ) = ∑ i ∈ s, ∑ j ∈ s, character (i-j) x := by
  rw [K,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,polynomial,map_sum,sum_mul]
  simp only [mul_sum,character,row_sub,wave.sub]

lemma terms (s : Finset (Pt k)) (i : Pt k) :
    finite (fun x => ∑ j ∈ s, character (i-j) x) :=
  finite.sum fun _ _ => finite.wave _

lemma bounded (s : Finset (Pt k)) : finite (fun x => (K s x:ℂ)) := by
  simp_rw [expand]
  exact finite.sum fun i _ => terms s i

lemma mass (s : Finset (Pt k)) : take (fun x => (K s x:ℂ)) = s.card := by
  simp_rw [expand]
  rw [Integral.sum (fun i _ => terms s i)]
  have he (i : Pt k) (hi : i ∈ s) : take (fun x => ∑ j ∈ s, character (i-j) x) = 1 := by
    rw [Integral.sum (f:=fun j => character (i-j)) (fun _ _ => finite.wave _)]
    simp [character_integral,hi]
  rw [sum_congr rfl he]
  simp

lemma rotated (I : Box) (i : Fin I.n) (x : Vec I.n) (m : Pt I.n) :
    character (m+axis i) x - character (I.rotate i m) x =
    if m i + 1 = (I.H i:ℤ) then
      (wave (x i) - wave ((1-I.H i)*x i)) * character m x else 0 := by
  split
  next h =>
    have e : I.rotate i m = m + ((1:ℤ)-I.H i) • axis i := by
      funext j
      by_cases he : j = i
      · subst j
        simp [Box.rotate,h,axis]
        omega
      · simp [Box.rotate,he,axis]
    rw [e,char_shift,sub_mul,character,character,row_add,wave.add]
    have h₁ : rowValue (((1:ℤ)-I.H i) • axis i) x = (1-I.H i)*x i := by
      simp [rowValue,axis,Pi.single_apply,mul_ite,ite_mul]
    rw [h₁,mul_comm (wave (rowValue m x))]
  next h =>
    have e : I.rotate i m = m+axis i := by
      funext j
      by_cases he : j = i <;> simp [Box.rotate,he,h,axis]
    rw [e,sub_self]

lemma boundary (I : Box) (i : Fin I.n) (x : Vec I.n) :
    (wave (x i)-1)*polynomial I.sites x =
      (wave (x i) - wave ((1-I.H i)*x i))*polynomial (I.top i) x := by
  have h := sum_congr (rfl : I.sites = I.sites) (fun m _ => rotated I i x m)
  rw [sum_sub_distrib,I.rotate_sum i (fun m => character m x),← sum_filter,← mul_sum] at h
  simp_rw [char_shift] at h
  rw [← mul_sum,← sub_one_mul] at h
  exact h

lemma off (I : Box) (i : Fin I.n) (x : Vec I.n) (hr : 0 < r)
    (hx : r ≤ |residual (x i)|) :
    K I.sites x ≤ (1/r^2)*K (I.top i) x := by
  have h := congrArg norm (boundary I i x)
  rw [norm_mul,norm_mul] at h
  have hu := norm_sub_le (wave (x i)) (wave ((1-I.H i)*x i))
  rw [wave.norm,wave.norm] at hu
  have he : r*‖polynomial I.sites x‖ ≤ ‖polynomial (I.top i) x‖ := by
    linarith only [h,mul_le_mul_of_nonneg_right hu (norm_nonneg (polynomial (I.top i) x)),
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)).trans
        (wave.lower _)) (norm_nonneg (polynomial I.sites x)), norm_nonneg (polynomial (I.top i) x)]
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),K,K,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he _

end Fejer
end FourTerm
