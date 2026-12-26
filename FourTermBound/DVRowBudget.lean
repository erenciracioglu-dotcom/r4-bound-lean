module

public import FourTermBound.DVRowsToTop
public import FourTermBound.DVPrincipalInput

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

def hasRows (J : Box) (b L : ℝ) (A : DI.Item) (w : Pt n → ℝ)
    (X : Line n A.d) (S₀ : DK.Frame A.k) (Y : Pt n → Vec A.k)
    (K₀ : Vec A.d →ₗ[ℝ] Vec A.d) (P : DI.Sample.Path n J.n) :=
  ∃ (g₀ : Orbit J.n A.d A.k) (D : DJ.Expansion A.F (b^2)),
    exp (-b) ≤ A.score (whole J) (w ∘ site P) g₀ ∧
    Nonempty (RowData A.F (Signal.hidden D J.sites (w ∘ site P) g₀.X g₀.Z)
      J L X S₀ Y K₀ P g₀)

lemma hasRows.top (C : FixedRows A.F L X S₀ Y K₀)
    (hB : (4*(A.k:ℝ)+2)*L ≤ B) (h : hasRows J b L A w X S₀ Y K₀ P) :
    hasTop J b B A w (ambient X S₀ C.ambientZ) K₀ P := by
  obtain ⟨g₀,D,hg,⟨T⟩⟩ := h
  obtain ⟨q,hq⟩ := T.solve C hB
  exact ⟨g₀,D,q,hg,hq⟩

lemma Param.raise {K : Vec d →ₗ[ℝ] Vec d} (h : Param K L) (hb : L ≤ B) : Param K B :=
  ⟨h.integral,fun u t ht hu i => (h.size u t ht hu i).trans
    (mul_le_mul_of_nonneg_right (exp_monotone hb) ht)⟩

def joinedCost (b : ℝ) := b^6600

lemma joined_room (hb : 100 ≤ b) (hf : Data F b) :
    joinedCost b ≤ topCost b ∧ (4*(k:ℝ)+2)*joinedCost b ≤ topCost b := by
  have hl : 0 ≤ joinedCost b := by unfold joinedCost; positivity
  have hh : 10000*(b*joinedCost b) ≤ topCost b :=
    factor_cost (i:=6600) (j:=7100) hb (by decide)
  refine ⟨pow_le_pow_right₀ (by linarith only [hb]) (by decide),?_⟩
  rw [← mul_assoc] at hh
  exact (mul_le_mul_of_nonneg_right (by linarith only [hb,hf.central] :
    4*(k:ℝ)+2 ≤ 10000*b) hl).trans hh

theorem rows_suffice (hb : 100 ≤ b) (hf : Data A.F b)
    (C : FixedRows A.F (joinedCost b) X S₀ Y K₀)
    (h : exp (-(joinedCost b)) ≤ R.prob (hasRows J b (joinedCost b) A w X S₀ Y K₀)) :
    ∃ (g : Orbit n A.d A.k) (K : Vec A.d →ₗ[ℝ] Vec A.d),
      g.X 0 = 0 ∧ Param K (topCost b) ∧
        exp (-(topCost b)) ≤ R.prob (hasTop J b (topCost b) A w g K) := by
  obtain ⟨hl,hB⟩ := joined_room hb hf
  exact ⟨ambient X S₀ C.ambientZ,K₀,map_zero X,C.param.raise hl,
    (exp_monotone (neg_le_neg hl)).trans
      (h.trans (Rule.prob_mono fun _ _ h' => h'.top C hB))⟩

end DH
end FourTerm
