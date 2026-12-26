module

public import FourTermBound.DVFrameParam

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


open DK
namespace Axes
variable (S : Frame d) {x y : Vec d}

variable (hd : (d:ℝ) ≤ L) (hg : S.good L)

def solveCost (d : ℕ) (L : ℝ) := (6*d+1)*L

lemma cleared (p : Pt d) :
    (denominator S:ℝ) • inverse S (asReal p) = asReal (numerator S p) := by
  have he := fraction S p 1 Nat.one_pos
  rw [Nat.mul_one,show DQ.frac 1 p = asReal p by ext; simp [DQ.frac,asReal]] at he
  have hp := denominator_pos S
  rw [he]
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,DQ.frac,asReal,mul_div_cancel₀ _ (by positivity :
    (denominator S:ℝ) ≠ 0)]

include hd hg
lemma inverse_size (hu : Bounded x b) (hb : 0 ≤ b) :
    Bounded (inverse S x) (exp ((2*d+1)*L)*b) := by
  intro i
  apply (lift_bound hd hg hu i).trans
  rw [show (2*(d:ℝ)+1)*L = L+2*d*L by ring,exp_add,mul_assoc (exp L)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd,add_one_le_exp L]) (by positivity)

lemma inverse_low : LowMap (solveCost d L) (inverse S) := by
  have hL : 0 ≤ L := (Nat.cast_nonneg _).trans hd
  have hm : 0 ≤ (d:ℝ)*L := by positivity
  refine ⟨fun u t ht hu i => ?_,denominator S,denominator_pos S,?_,
    fun p => ⟨_,cleared S p⟩⟩
  · exact (inverse_size S hd hg hu ht i).trans
      (mul_le_mul_of_nonneg_right (exp_monotone (by unfold solveCost; linarith only [hm])) ht)
  exact (denominator_le hd hg).trans (exp_monotone (by
    unfold solveCost
    linarith only [hm,hL]))

lemma parameter : Param (kernel S) (solveCost d L) := by
  constructor
  · intro p
    have h : free S (asReal p) = asReal (fun i => if i ∈ S.free then p i else 0) := by
      ext i
      simp [free_at,asReal]
    refine ⟨numerator S (fun i => if i ∈ S.free then p i else 0),?_⟩
    rw [kernel,LinearMap.smul_apply,LinearMap.comp_apply,h]
    exact cleared S _
  intro x t ht hx i
  have he : Bounded (free S x) t := by
    intro j
    rw [free_at]
    split
    · exact hx j
    rwa [abs_zero]
  rw [kernel,LinearMap.smul_apply,LinearMap.comp_apply,Pi.smul_apply,smul_eq_mul,
    abs_mul,Nat.abs_cast]
  apply (mul_le_mul (denominator_le hd hg) (inverse_size S hd hg he ht i)
    (abs_nonneg _) (exp_pos _).le).trans
  rw [← mul_assoc,← exp_add,show 4*(d:ℝ)*L+(2*d+1)*L = solveCost d L by
    unfold solveCost; ring]

end Axes

end DH
end FourTerm
