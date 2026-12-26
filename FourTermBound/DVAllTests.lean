module

public import FourTermBound.DVIndividual

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI
variable {I : Box} {C D n : ℕ} {t c b R : ℝ} {f : Pt I.n → ℝ}

lemma constant_inc (hC : 100000 ≤ C) : C ≤ C^8 :=
  le_self_pow₀ (by omega) (by decide)

theorem Individual.uniform (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (h : Individual C c) : Uniform (C^8) c := by
  intro I b t hn hb ht ht' hs hI
  let R := separate C I.n t
  have hR : 100 ≤ R := separate_large hC I.n t
  have hr : 1 ≤ R := by linarith only [hR]
  have he : R^8 ≤ b := (separate_fit C I.n t).trans hs
  have hu := sep_score hR he
  refine ⟨Cover.fixed hR (C^8) b t,
    (Cover.fixed_card hR _ _ _).trans (exp_monotone
      ((pow_le_pow_right₀ hr (by decide : (6:ℕ) ≤ 8)).trans he)),
    fun _ hm => Cover.fixed_ok hR hm,?_⟩
  intro f hf hmean
  have hl : I.Long (R^8) := fun i => he.trans ((show b ≤ 3*b by linarith only [hb]).trans (hI i))
  obtain ⟨A,hA,V,hV,hg⟩ := h I t hn ht ht' hl f hf hmean
  have hx : R^5 ≤ b := hu.trans (by linarith only [hb])
  obtain ⟨G,hm,g,hg'⟩ := Cover.common hR (constant_inc hC) hx hA V.present
    (a:=fun z => f z-(1+2*c)*avg I.sites f)
    (fun _ hz => sep_bound hc hc' hf (hV.subset hz)) hg
  exact ⟨G,hm,V,DP.enlarge hV ((le_self_pow₀ hr (by decide : (5:ℕ) ≠ 0)).trans hu),
    g,(exp_monotone (neg_le_neg hu)).trans hg'⟩

end DI
end FourTerm
