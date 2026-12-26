module

public import FourTermBound.DVSecondCut

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

/-- DU §3 before substituting the scale choices. The same original score a is
used for both center selections. The first center controls the spatial displacement. -/
theorem two_cuts {I : Box} {m d k : ℕ} {ε T B c M : ℝ} (G : Joint I.n m d k)
    {F : Test d k} (hF : Data F B) (hT : 0 ≤ T)
    (hε : 0 < ε) (he : ε ≤ 1/10)
    (a : Pt I.n → ℝ) (hm : 0 ≤ M) (hc : 0 ≤ c) (ha : ∀ x ∈ I.sites, a x ≤ M)
    (ht : c + 2*ε*((I.n:ℝ)+d)*M + 2*ε*I.n*M < avg I.sites a) :
    ∃ (J : Box) (j : Cut J I) (x₀ : Pt I.n) (R : Orbit m d k) (Z : Fin k → Quad J.n)
      (n₁ : ℕ),
      x₀ ∈ I.sites ∧ n₁ ≤ I.n+d ∧ J.n ≤ n₁+k*m ∧
      I.volume - shiftLoss (I.n+d) ε - shiftLoss (n₁+k*m) ε ≤ J.volume ∧
      (∀ x ∈ J.sites, ∀ i, |(j.atPt x i:ℝ)-x₀ i| ≤ ε * I.H i) ∧
      c < avg J.sites (a ∘ j.atPt) ∧
      ∀ x ∈ J.sites, ∀ u, Bounded (asReal u) T → ∀ w,
        |G.atXY F (j.atPt x) u w - R.translate F u (value Z x + w)| ≤ testLoss d m B T ε := by
  obtain ⟨L,b,v,hb,h₁⟩ := linear_cut I G.spatial hε he a hm
    (show 0 ≤ c+2*ε*((I.n:ℝ)+d)*M by positivity) ha ht
  obtain ⟨R,hx,hy,hr⟩ := G.first F hb
  obtain ⟨W,hw⟩ := R.expand
  have hn : (L.n:ℝ) ≤ (I.n:ℝ)+d := by exact_mod_cast hb.dim
  have h₂ : c+2*ε*L.n*M < avg L.sites (a ∘ b.atPt) :=
    lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (by positivity)) hm)) h₁
  obtain ⟨J,j,v',hj,h₃⟩ := linear_cut L W.rows hε he (a ∘ b.atPt) hm hc
    (fun x h => ha _ (b.into x h)) h₂
  obtain ⟨P,Z,h₄⟩ := R.second hF hε.le hT hx hy hw hj
  refine ⟨J,b.comp j,b.base,P,Z,L.n,hb.centered,hb.dim,hj.dim,
    (sub_le_sub hb.volume le_rfl).trans hj.volume,?_,?_,?_⟩
  · intro x h i
    rw [Cut.comp_at]
    exact hb.displacement _ (j.into x h) i
  · simpa only [Function.comp_def,Cut.comp_at] using h₃
  · intro x h u hu w
    rw [Cut.comp_at,hr]
    exact h₄ x h u hu w

end FourTerm
