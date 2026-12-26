module

public import FourTermBound.DVDNBatch

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {α : Type} {Q : Rule α} {bad : α → Prop} (D : Parameters p I.n d)
    (Ψ : α → Pt D.box.n → Pt I.n)

def productive (δ t : ℝ) (f : Pt I.n → ℝ) (i : α) : Prop :=
  (∃ R : Cut D.box I, Ψ i = R.atPt) ∧
    (1-δ)*t ≤ avg D.box.sites (f ∘ Ψ i)

/-- DN §5 from the productive fraction at the chosen center, the
DQ allowance of §1 and DI (1) with its uniform list. -/
theorem shared (uni : DI.Uniform C c) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hd : δ ≤ c/4) (call : Call p C δ w t I f U)
    (hu : δ*t/2 ≤ Q.prob (productive D Ψ δ t f))
    (he : Q.prob bad ≤ exp (-((p:ℝ)^2))) :
    ∃ (A : DI.Item) (V : Progressions D.box.n),
      A.allowed C (B p) t ∧ DI.Slice (B p) D.box V ∧
      exp (-(B p^5)) ≤ Q.prob (fun i => ¬ bad i ∧
        DI.Hit (B p) c t D.box (f ∘ Ψ i) A V) := by
  have hh := keep call hu he
  have hs : ∀ i ∈ Q.nodes, productive D Ψ δ t f i ∧ ¬ bad i →
      Sparse D.box (f ∘ Ψ i) ∧ (1-δ)*t ≤ avg D.box.sites (f ∘ Ψ i) := by
    intro i _ hi
    obtain ⟨⟨R,hr⟩,hl⟩ := hi.1
    rw [hr] at hl ⊢
    exact ⟨R.sparse call.sparse,hl⟩
  obtain ⟨A,V,ha,hv,hg⟩ := DI.select (f:=fun i => f ∘ Ψ i) uni hc hc' hd
    call.target call.below D.pos call.forecast.large (D.dim call) D.long (D.size call) hh hs
  exact ⟨A,V,ha,hv,hg.trans (Rule.prob_mono fun _ _ h => ⟨h.1.2,h.2⟩)⟩

end DN

end FourTerm
