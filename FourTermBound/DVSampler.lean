module

public import FourTermBound.DVDNReturns

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DT DN
attribute [local irreducible] K E B P T rank

/-- Remaining chart and sampler assertion. For each prepared state
choose a chart and a common law attaining the productive fraction of
DN, the exceptional allowance of DQ, and the transfer of DS. The law
is chosen before specifying the group, test and physical slice. -/
def ToSampler (C : ℕ) (δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (A : DN.Chart p w U) (Q : Rule (Drawn A)),
      δ*t/2 ≤ Q.prob (productive A.parameters (fun L => L.R.site) δ t f) ∧
      Q.prob (fun L => ¬ L.Good) ≤ exp (-((p:ℝ)^2)) ∧ Returns Q

variable {C : ℕ} {c δ : ℝ}

theorem ToSampler.original (h : ToSampler C δ) (di : DI.Uniform C c)
    (hc : 0 < c) (hc' : c ≤ 1/4) (hd : δ ≤ c/4) : ToOriginal C c δ := by
  intro p w t I f d U call
  obtain ⟨A,Q,hu,he,hr⟩ := h _ _ _ _ _ _ _ call
  obtain ⟨item,V,⟨hg,hF⟩,hv,hs⟩ := shared A.parameters (fun L : Drawn A => L.R.site)
    di hc hc' hd call hu he
  let Z : Window A := ⟨item,hF,V,hv⟩
  have hw : exp (-(B p^5)) ≤ Q.prob (winning Z (fun i => f i-(1+c)*t)) :=
    hs.trans (Rule.prob_mono fun _ _ hh => ⟨not_not.mp hh.1,hh.2⟩)
  obtain ⟨L,_,_,g,H,G,hb,hy⟩ := hr Z _ (DN.signed call.sparse hc call.target hw) hw
    (enough_pairs call Z.outputs hg)
  exact ⟨item.d,item.k,Z.setup,Z.outputs,L.modular Z H g,hg,Z.intervals,L.model Z,G,
    A.center,⟨Z.axes⟩,hb,hy⟩

theorem sampler_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hd : δ ≤ c/4) (di : DI.Uniform C c) (h : ToSampler C δ) : Claim :=
  original_conditional hC hc hc' hδ (by linarith only [hd,hc']) (h.original di hc hc' hd)

end FourTerm
