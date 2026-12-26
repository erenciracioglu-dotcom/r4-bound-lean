module

public import FourTermBound.DVSpatialCosts

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing

variable {I J : Box} {n a l d k : ℕ}

def Joint.pull (G : Joint I.n n d k) (j : Cut J I) : Joint J.n n d k :=
  ⟨G.X ∘ j.atPt,G.Y,G.Z ∘ j.atPt,fun i => (G.horiz i).pull j,G.horiz',
    fun i => (G.central i).pull j⟩

lemma chart_value (U : Fiber I d) (j : Cut J I) (b : Vec d) (x : Pt J.n) :
    value (chartPolys U j b) x = value (chartPolys U (idCut I) b) (j.atPt x) := by
  funext i
  simp only [value,chartPolys,Quad.minus_eval,Quad.pull_eval,idCut_at]

lemma Coordinates.cut {U : Fiber I d} {b : Vec d} {H : Fin a → Pt d} {S : Vec a}
    {e : Fin a → Vec d → ℝ} {v : ℝ}
    (h : Coordinates I (chartPolys U (idCut I) b) H S e v) (j : Cut J I) :
    Coordinates J (chartPolys U j b) H S e v := by
  intro i hi
  rw [chart_value]
  exact h _ (j.into i hi)

namespace Blocks

def observe (R : Blocks n a l) (V : Progressions n) (S : Vec a) (z : Pt a) (φ : Pt n → ℝ) :=
  massFactor S * avg V.support (fun u => if R.products u = z then φ u else 0)

def loads (R : Blocks n a l) (V : Progressions n) (S : Vec a) (z : Pt a) :=
  R.observe V S z (fun _ => 1)

variable {R : Blocks n a l} {V : Progressions n} {S : Vec a} {z : Pt a}
    {φ ψ : Pt n → ℝ} {M ε : ℝ}

lemma observe_le (hs : ∀ i, 0 < S i) (h : ∀ u ∈ V.support, φ u ≤ ψ u) :
    R.observe V S z φ ≤ R.observe V S z ψ := by
  apply mul_le_mul_of_nonneg_left _ (factor_pos hs).le
  apply avg.mono
  intro u hu
  split
  · exact h u hu
  · exact le_rfl

lemma observe_nonneg (hs : ∀ i, 0 < S i) (h : ∀ u ∈ V.support, 0 ≤ φ u) :
    0 ≤ R.observe V S z φ := by
  apply mul_nonneg (factor_pos hs).le
  apply avg.nonneg
  intro u hu
  split
  · exact h u hu
  · exact le_rfl

lemma observe_cap (hs : ∀ i, 0 < S i) (hm : R.loads V S z ≤ M)
    (h : ∀ u ∈ V.support, 0 ≤ φ u ∧ φ u ≤ 1) :
    0 ≤ R.observe V S z φ ∧ R.observe V S z φ ≤ M :=
  ⟨observe_nonneg hs (fun u hu => (h u hu).1),
    (observe_le hs (ψ:=fun _ => 1) (fun u hu => (h u hu).2)).trans hm⟩

lemma observe_err (hs : ∀ i, 0 < S i) (hm : R.loads V S z ≤ M) (he : 0 ≤ ε)
    (h : ∀ u ∈ V.support, |φ u - ψ u| ≤ ε) :
    |R.observe V S z φ - R.observe V S z ψ| ≤ ε * M := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hm he)
  rw [observe,observe,← mul_sub,← avg.sub,abs_mul,abs_of_nonneg (factor_pos hs).le,
    loads,observe,mul_left_comm,← avg.mul]
  apply mul_le_mul_of_nonneg_left _ (factor_pos hs).le
  apply le_trans (avg.abs_le_avg _ _)
  apply avg.mono
  intro u hu
  by_cases ht : R.products u = z
  · simpa only [ite_eq_left ht,mul_one] using h u hu
  · simp [ht]

lemma observe_profile (R : Blocks n a l) (V : Progressions n) (S : Vec a) (z : Pt a)
    (F : Test d k) (G : Orbit n d k) (Z : Vec k) :
    R.observe V S z (fun u => G.translate F u Z) =
      profile (R.sample V F G) (massFactor S) z Z := rfl

end Blocks
end FourTerm
