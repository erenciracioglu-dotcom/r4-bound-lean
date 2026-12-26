module

public import FourTermBound.DVMenuCost
public import FourTermBound.DVLocalScore
public import FourTermBound.DVSimpleLists

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

open Menu
variable (call : Call p C δ w t I f U)
  (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1) (hs : alignedScore R Z L hg G a₁)
  (hw : winning Z a₁ R) (hl : G.limited Z.intervals)

include call ha hs hw hl in
lemma final_parts (hq : 0 < q) (hq' : q ≤ pieces (cost p w))
    (hn : localList R Z L hg G a₁ N q (pieces (cost p w))) :
    Prepared (finalBudget p w) N Z a₁ R := by
  have ht := final_cost A.big w
  have hb := (budget_ge p w).trans (final_large A.big w).1
  have hm := (exp_monotone (le_self_pow₀
    (by linarith only [A.big,hb] : 1 ≤ finalBudget p w) (by decide : (20000:ℕ) ≠ 0))).trans
      (final_allow call A.big).2
  have hd : (A.total:ℝ) ≤ B p := A.parameters.dim call
  exact prepare_local R Z L hg G a₁ N ha hs (ht.loss hd) call hb hm ht.partition
    hn hw hl (Parts.plan Z.V hq ht.many hq')

def adapted (N : Finset (Pt I.n → ℝ)) (Z : Window A) (a : Pt I.n → ℝ) (R : Drawn A) :=
  winning Z a R ∧ ∃ (hg : R.Good) (L : Right Z) (G : Factors Z.outputs),
    G.limited Z.intervals ∧ alignedScore R Z L hg G a ∧
    ∃ q, 0 < q ∧ q ≤ pieces (cost p w) ∧ localList R Z L hg G a N q (pieces (cost p w))

include call ha in
theorem adapted_prepared (h : adapted N Z a₁ R) :
    Prepared (finalBudget p w) N Z a₁ R := by
  obtain ⟨hw,hg,L,G,hl,hs,q,hq,hq',hn⟩ := h
  exact final_parts R Z L hg G a₁ N call ha hs hw hl hq hq' hn

end Segment
end DN
end FourTerm
