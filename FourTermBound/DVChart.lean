module

public import FourTermBound.DVResidue

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace Local
variable {n d k m a : ℕ} {v L μ g r : ℝ} {V : Window d k}
    {I : Box} {f : Pt I.n → ℝ} {P : Fin d → Quad I.n} {Z : Fin k → Quad I.n}
    {t : Pt d}

/-- DU (6) after freezing the spatial argument. The lift at each site in the chart is
the unique nearest integer vector. The required residue class is imposed on that vector. -/
def ChartScore (I : Box) (f : Pt I.n → ℝ) (g : ℝ) (P : Fin d → Quad I.n)
    (Z : Fin k → Quad I.n) (V : Window d k) (m : ℕ) (t : Pt d) (v μ : ℝ) : Prop :=
  0 < ∑ x ∈ I.sites, if sheet (value P x) v m t then
    (f x-g) * liftedWeight V v (value P x) (value Z x) - μ else 0

lemma chart_term (h : Regular V L) (hm : 0 < m) (hv : 0 < v) (hu : v ≤ 1/4)
    (b : Vec d) (z : Vec k) (t : Pt d) (c μ : ℝ) :
    (if sheet b v m t then c * liftedWeight V v b z - μ else 0) =
    c * liftedWeight (rematrix V m) (v/m) (rescale m t b) (translate V t z) -
    (if block (rescale m t b) (v/m) then μ else 0) := by
  rw [sheet_iff _ _ hm hv hu]
  split
  next h₁ => rw [scale_weight hm hv hu h₁]
  next h₁ =>
    have hw : liftedWeight (rematrix V m) (v/m) (rescale m t b) (translate V t z) = 0 := by
      rw [weight_corrected (rematrix_reg h m)]
      by_contra hn
      have ht := weight_block (rematrix_reg h m) (show 0 < v/(m:ℝ) by positivity) hn
      have hp : 0 < v/(m:ℝ) := by positivity
      exact h₁ fun i => (ht i).trans (by linarith only [hp])
    rw [hw,mul_zero,sub_zero]

theorem ChartScore.scale (hs : ChartScore I f g P Z V m t v μ)
    (h : Regular V L) (hm : 0 < m) (hv : 0 < v) (hu : v ≤ 1/4) :
    ∃ (A : Fin d → Quad I.n) (Z' : Fin k → Quad I.n),
      Margin I f g A Z' (rematrix V m) (v/m) μ := by
  obtain ⟨A,hA⟩ := scaled_quad P t m
  obtain ⟨Z',hZ⟩ := translated_quad Z V t
  refine ⟨A,Z',?_⟩
  unfold Margin
  simp only [hA,hZ,← chart_term h hm hv hu]
  exact hs

theorem ChartScore.ordinary (hs : ChartScore I f g P Z V m t v μ)
    (ha : 0 < a) (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1)
    (h : Regular V L) (hl : 0 ≤ L) (hm : 0 < m) (hv : 0 < v) (hu : v ≤ 1/4)
    (hr : 0 < r) (hr' : r ≤ 1/2) (herr : 2*(L*(2+d)*r) ≤ μ) :
    ∃ (Q : Fin (d+k) → Quad I.n) (u : ℝ), v/m*r/4 ≤ u ∧ u ≤ v/m*r ∧
      Score I f Q u ((1+(a:ℝ)⁻¹)*u) (discount g a (d+k)) := by
  obtain ⟨_,_,h₁⟩ := hs.scale h hm hv hu
  exact one_radius ha hf hg (rematrix_reg h m) hl (by positivity)
    (small_div hm hv hu) hr hr' herr h₁

end Local
end FourTerm
