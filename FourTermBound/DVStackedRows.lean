module

public import FourTermBound.DVCollectRows
public import FourTermBound.DVReflectedRows
public import FourTermBound.DVParamBounds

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


namespace Stacked
variable {D₀ : Finset (Pt d)} {S : Frame d} {X : Line J.n d}

/-- Each equation may start with different slow and rational pieces. -/
def Separate (J : Box) (L : ℝ) (D₀ : Finset (Pt d)) (X : Line J.n d) :=
  ∀ p ∈ D₀, ∃ E R : Line J.n d, Slow J L E ∧ RationalAt L R ∧
    ∀ y, rowValue p (X y-E y-R y) = 0

def Joint (J : Box) (L : ℝ) (D₀ : Finset (Pt d)) (X : Line J.n d) :=
  ∃ E R : Line J.n d, Slow J L E ∧ RationalAt L R ∧
    ∀ y p, p ∈ D₀ → rowValue p (X y-E y-R y) = 0

def fit (S : Frame d) (U₀ : Fin d → Line J.n d) :=
  combineLines fun i => matrixLine S (U₀ i)

def returnMap (S : Frame d) (U₀ : Fin d → Line J.n d) :=
  Cluster.via (inverse S) (fit S U₀)

lemma fitted (S : Frame d) (F : Fin d → Line J.n d) (y : Pt J.n) (i : Fin d) :
    rowValue (S.M i) (returnMap S F y) = rowValue (S.M i) (F i y) :=
  solves S (fit S F y) i

lemma slow (hf : (d:ℝ) ≤ L) (hs : S.good L) {F : Fin d → Line J.n d}
    (hu : ∀ i, Slow J L (F i)) :
    Slow J (Axes.solveCost d L+(L+(L+L))) (returnMap S F) := by
  have he : Slow J (L+(L+L)) (fit S F) :=
    Collected.slow (u:=fun i y => rowsMap S (F i y)) fun i => (hu i).rows hf hs
  exact he.through (Axes.inverse_low S hf hs)

lemma rational (hf : (d:ℝ) ≤ L) (hs : S.good L) {F : Fin d → Line J.n d}
    (hu : ∀ i, RationalAt L (F i)) :
    RationalAt (Axes.solveCost d L+d*L) (returnMap S F) := by
  have he : RationalAt (d*L) (fit S F) :=
    Collected.rational (g:=fun i y => rowsMap S (F i y)) fun i => (hu i).rows S
  exact he.through (Axes.inverse_low S hf hs)

lemma replace (S : Frame d) (U V : Fin d → Line J.n d)
    (h : ∀ i, i ∉ S.free → ∀ y, rowValue (S.M i) (X y-U i y-V i y) = 0) (y) :
    S.space.mem (X y-returnMap S U y-returnMap S V y) := by
  apply (S.mem _).mpr
  intro i hi
  have ht := h i hi y
  have eq (x z : Vec d) :
      rowValue (S.M i) (x-z) = rowValue (S.M i) x - rowValue (S.M i) z := by
    simp only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [eq,eq,fitted,fitted]
  rwa [eq,eq] at ht

end Stacked

end DH
end FourTerm
