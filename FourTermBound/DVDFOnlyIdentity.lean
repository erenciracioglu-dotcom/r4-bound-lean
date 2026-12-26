module

public import FourTermBound.DVDFLabelMass

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

open DI.Sample
variable [Fintype β] {U : Fin n → ℕ} {S : Progressions m} {M : Finset ℕ}
  {φ : Slopes n m → Pt n → ℝ}


variable {I J : Box} {N : ℕ} {W : Progressions I.n} {T : Progressions J.n}
  {A : Fin I.n → ℕ} {f e : Pt I.n → ℝ}

variable {H k : ℕ} {ε : ℝ}

/-- A finite change of basis. All period choices and weights are
explicit. No approximation or inverse assertion enters here. -/
def Formula : Prop :=
  ∀ (n m : ℕ) (U : Fin n → ℕ) (S : Progressions m) (V : Progressions n) (B : ℝ),
    1000 ≤ B → V.step = 1 → Identifies (radix B) B U S V (list B)

theorem Formula.arithmetic (h : Formula) (D : ℕ) : Arithmetic D := by
  intro I J N A T b _ hr _ hs
  have hb := hr.large
  have hg : 1000 ≤ scalarCost b := by linarith only [hb,width_cost hb]
  refine ⟨labels (ceiling (scalarCost b)),radix _,list _,choose_moduli hg,?_⟩
  intro W hv
  have hw := wide hr hs hv
  exact realize hw.lower hs.dim hs.step hw.site hw.path (h _ _ _ _ _ _ hg hv.unit)


end DF.Residues
end FourTerm
