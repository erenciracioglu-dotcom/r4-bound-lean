module

public import FourTermBound.DVXPartnerSized

@[expose] public section

/-!
# Two tools for the choice of the sizes

Written by Claude (step C7 for `SampleContacts`, the numerical part).

* `data_raise`: the size conditions of a test hold at every larger size.
* `partnerScale_le`: the comparison scale of the partner models at the slice
  scale `s` is at most `β^5 * s`, when the budget `β` is at least `100`, the
  number of variables is at most `β`, and `s` is at least `β^23` and at least
  the accuracy `g`. So the lists of `atlas_partners_sized` have size at most
  `exp (2 * (β^5 * s)^60 + 3)`: the power `60` of the slice scale, where
  `atlas_partners` has the power `10000`.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

open DN DN.LiftLaw DP DT Cubes Cubes.Count DH
open scoped ComplexConjugate

/-- The size conditions of a test hold at every larger size. -/
theorem data_raise {d' k' : ℕ} {F : Test d' k'} {b₁ b₂ : ℝ} (h : Data F b₁) (hb : b₁ ≤ b₂) :
    Data F b₂ :=
  ⟨h.large.trans hb,h.horiz.trans hb,h.central.trans hb,
    fun i j l => (h.coeff i j l).trans (exp_monotone hb),
    fun x y z w r hr hx hy hz hw hxy hzw => (h.lip x y z w r hr hx hy hz hw hxy hzw).trans
      (mul_le_mul_of_nonneg_right (exp_monotone hb) hr)⟩

/-- The comparison scale of the partner models is at most the fifth power of
the budget times the slice scale. -/
lemma partnerScale_le {n : ℕ} {s g β : ℝ} (hβ : 100 ≤ β) (hn : (n:ℝ) ≤ β) (hs : 1 ≤ s)
    (hg0 : 0 ≤ g) (hgs : g ≤ s) (hb : β^23 ≤ s) : partnerScale n s g β ≤ β^5 * s := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hs0 : 0 ≤ s := by linarith only [hs]
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  have hns : (n:ℝ)*s ≤ β*s := mul_le_mul_of_nonneg_right hn hs0
  have hns0 : 0 ≤ (n:ℝ)*s := mul_nonneg hn0 hs0
  have hp23 : 0 ≤ β^23 := pow_nonneg hβ0 23
  have hlam : partnerLevel n s g β ≤ (β+3)*s := by
    unfold partnerLevel
    linarith only [hns,hgs,hb]
  have hlam0 : 0 ≤ partnerLevel n s g β := by
    unfold partnerLevel
    linarith only [hns0,hs0,hp23,hg0]
  have hnet : partnerNet n s g β ≤ 100*(β+5)*s := by
    unfold partnerNet
    linarith only [hlam,hgs,hs]
  have hnet0 : 0 ≤ partnerNet n s g β := by
    unfold partnerNet
    linarith only [hlam0,hg0]
  have h6 : 6+18*(n:ℝ) ≤ 6+18*β := by linarith only [hn]
  have hprod : (6+18*(n:ℝ))*partnerNet n s g β ≤ (6+18*β)*(100*(β+5)*s) :=
    mul_le_mul h6 hnet hnet0 (by linarith only [hβ])
  have heta : partnerEta n s g β ≤ (6+18*β)*(100*(β+5)*s) + (β+5)*s := by
    unfold partnerEta
    linarith only [hprod,hlam,hgs,hs]
  have hk : partnerScale n s g β ≤ 4*((6+18*β)*(100*(β+5)*s) + (β+5)*s) + 3*β + 1 := by
    unfold partnerScale
    linarith only [heta,hn]
  refine hk.trans ?_
  have h3 : (1000000:ℝ) ≤ β^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hβ 3
    norm_num at h
    exact h
  have h5 : 1000000*β^2 ≤ β^5 := by
    calc 1000000*β^2 ≤ β^3*β^2 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = β^5 := by ring
  have h2 : 100*β ≤ β^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hβ hβ0
  have hA := mul_le_mul_of_nonneg_right h5 hs0
  have hB := mul_le_mul_of_nonneg_right h2 hs0
  have hC := mul_le_mul_of_nonneg_right hβ hs0
  have hβs : β ≤ β*s := le_mul_of_one_le_right hβ0 hs
  have hu : 0 ≤ β^2*s := mul_nonneg (by positivity) hs0
  linarith only [hA,hB,hC,hβs,hs,hu]

end DX
end FourTerm
