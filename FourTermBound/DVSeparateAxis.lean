module

public import FourTermBound.DVSlowAt
public import FourTermBound.DVLowAction

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


variable {u v : Line J.n d} {i : Fin J.n} {j : Fin d}

def edge (J : Box) (i : Fin J.n) := J.H i - 1

lemma edge_mem (i : Fin J.n) : edge J i • axis i ∈ J.sites := by
  rw [J.mem]
  intro j
  by_cases h : j = i
  · subst j
    have hp := J.pos i
    simp only [axis,Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,mul_one,edge]
    omega
  simp [axis,Pi.single_eq_of_ne h,J.pos]

lemma axis_bound (hu : Slow J L u) (i : Fin J.n) (j : Fin d) :
    (edge J i:ℝ) * |u (axis i) j| ≤ exp L := by
  have h := hu (edge J i • axis i) (edge_mem i) j
  rw [map_nsmul,Pi.smul_apply] at h
  simpa only [nsmul_eq_mul,abs_mul,Nat.abs_cast] using h

lemma zero_frac {x : ℝ} {p : ℤ} (h : x = p/(q:ℝ)) (hh : (q:ℝ)*|x| < 1) : x = 0 := by
  by_cases hq : q = 0
  · simp [h,hq]
  have he : (q:ℝ)*|x| = |(p:ℝ)| := by
    rw [h,abs_div,Nat.abs_cast,mul_div_cancel₀ _ (by positivity)]
  rw [he] at hh
  have hp : |p| < 1 := by exact_mod_cast hh
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hp
  rw [show p = 0 by omega] at h
  simpa only [Int.cast_zero,zero_div] using h

lemma separate_axis (hu : Slow J L u) (hv : RationalAt B v)
    (he : u (axis i) j + v (axis i) j = 0)
    (hs : exp (B+L) < edge J i) : u (axis i) j = 0 := by
  obtain ⟨q,_,hd,X,hX,_⟩ := hv
  have h := axis_bound hu i j
  have hp : 0 < (edge J i:ℝ) := (exp_pos _).trans hs
  have ht : (q:ℝ)*|u (axis i) j| < 1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_one,mul_left_comm]
    refine lt_of_le_of_lt (mul_le_mul hd h (by positivity) (exp_pos _).le) ?_
    rwa [← exp_add]
  have hf : v (axis i) j = (X (axis i) j:ℝ) / q := congrFun (hX _) j
  have hf' := zero_frac (x:=v (axis i) j) hf
  rw [show u (axis i) j = -v (axis i) j by linarith only [he],abs_neg] at ht
  linarith only [he,hf' ht]

end DH
end FourTerm
