module

public import FourTermBound.DVRowBudget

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

open Signal.Selection
variable {L B : ℝ} {S₀ : DK.Frame A.k} {K₀ : Vec A.d →ₗ[ℝ] Vec A.d}
  {Y : Pt n → Vec A.k} {X : Line n A.d}
  {P : DI.Sample.Path n J.n} {R : Rule (DI.Sample.Path n J.n)}


def RowInput (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (w : Pt I.n → ℝ) (A : DI.Item), Input I w → Data A.F b →
      exp (-b) ≤ (rule I J.n U).prob (observed J w b A) →
      ∃ (X : Line I.n A.d) (S₀ : DK.Frame A.k) (Y : Pt I.n → Vec A.k)
        (K₀ : Vec A.d →ₗ[ℝ] Vec A.d), FixedRows A.F (joinedCost b) X S₀ Y K₀ ∧
        exp (-(joinedCost b)) ≤ (rule I J.n U).prob (hasRows J b (joinedCost b) A w X S₀ Y K₀)

theorem RowInput.principal (h : RowInput D) : PrincipalInput D := by
  intro I J N U b hi hd hr w A hw hf hp
  obtain ⟨X,S₀,Y,K₀,C,hC⟩ := h I J N U b hi hd hr w A hw hf hp
  exact rows_suffice hr.large hf C hC

end DH
end FourTerm
