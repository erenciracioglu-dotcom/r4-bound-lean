module

public import FourTermBound.DVRealApplied

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}


namespace RealSection
variable (R : RealSection O) (M : Modular O)

lemma zero_comparison (ha : O.a = 0) (hl : R.fiber 0 = R.law) :
    R.Compares M 0 0 := by
  intro i _ _ _ _ u _ v _ r _
  have he : IsEmpty (Fin O.a) := by rw [ha]; infer_instance
  have h₀ : O.real i = 0 := Subsingleton.elim _ _
  have h₁ (z : Vec R.ℓ) :
      R.adjusted M 0 z i u v r = R.test M i u v r z 0 := by
    have hm : mat (0 : Fin k → Vec O.a) (O.real i-R.out z) = 0 := by
      funext j
      simp [mat]
    have ht : shape (radius (B p)) (O.real i - R.out z) = 1 :=
      prod_eq_one fun j _ => isEmptyElim j
    rw [adjusted,ht,hm]
    simp only [ha,pow_zero,mul_one,one_mul]
  simp only [raw,mix,h₀,hl,h₁,sub_self,abs_zero,Pi.zero_apply,le_refl]

lemma zero_site (O : Outputs S) : SiteBound O 0 := by
  unfold SiteBound
  simp only [Pi.zero_apply,mul_zero,avg,sum_const_zero,zero_div]
  exact (mul_pos S.μ_pos (exp_pos _)).le

end RealSection
end DT
end FourTerm
