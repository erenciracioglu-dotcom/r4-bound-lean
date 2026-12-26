module

public import FourTermBound.DVDispatch
public import FourTermBound.DVSanity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


attribute [local irreducible] K E B P

def Compressed (p d : ℕ) (w t₁ : ℝ) (I : Box) (f : Pt I.n → ℝ) (d₀ k₀ u : ℕ) : Prop :=
  ∃ (T : Box) (l : Cut T I) (A : Fin (d+k₀) → Quad T.n) (w' : ℝ),
    0 < T.n ∧ T.n ≤ I.n + d₀ + k₀*u ∧ I.volume - P p ^ 30 ≤ T.volume ∧
    w * exp (-widthCost p) ≤ w' ∧ w' ≤ w ∧
    Score T (f ∘ l.atPt) A w' ((1+gap p)*w') (t₁/(1+gap p)^(d+k₀))

/-- The prepared-box conclusion from the sampler through DU, still conditional. -/
def PreparedGain (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ d₀ k₀ u : ℕ, GroupSize C t d₀ k₀ ∧ u ≤ d*(2*pairs p+1) ∧
      Compressed p d w ((1+c)*t) I f d₀ k₀ u

variable {p C : ℕ} {c δ : ℝ}

lemma combine_costs {x y z t : ℝ}
    (h₁ : x - (p:ℝ)^190*K p^10 ≤ y) (h₂ : y - K p ^ 13 ≤ z)
    (h₃ : z - P p ^ 30 ≤ t) : x - loss p ≤ t := by
  rw [loss, ← sub_sub, ← sub_sub]
  exact (sub_le_sub ((sub_le_sub h₁ le_rfl).trans h₂) le_rfl).trans h₃

theorem split_step (a : Large p C c δ) (dk : Preparation C) (gain : PreparedGain C c δ) :
    Improvement p c := by
  intro s v r
  obtain ⟨L,j,h⟩ := freeze_ready a.large v r
  obtain ⟨I,k,U,q⟩ := dk _ _ _ _ _ _ _ _ _ _ (h.input v r a)
  obtain ⟨d₀,k₀,u,hg,hu,T,l,A,w',hn,hn',hcost,hlo,hhi,hscore⟩ :=
    gain _ _ _ _ _ _ _ (h.call v r a q)
  obtain ⟨hx,hy⟩ := group_dims a.large a.constant (a.target_bounds v.target v.below r.g).1 hg
  let t : State := ⟨T,((s.f ∘ j.atPt) ∘ k.atPt) ∘ l.atPt,s.d+k₀,A,w',
    growth c s.g (s.d+k₀) p⟩
  refine ⟨t,d₀,k₀,u,(j.comp k).comp l,hx,hy,hu,rfl,hn,?_,?_,rfl,hlo,hhi,
    combine_costs h.cost q.large hcost,hscore⟩
  · have h₁ := q.count.trans (Nat.add_le_add_right h.n s.d)
    exact hn'.trans (Nat.add_le_add_right (Nat.add_le_add_right h₁ _) _)
  · funext x
    simp only [t,Function.comp_apply,Cut.comp_at]

/-- Explicit conditional checkpoint. Preparation and the analytic gain are separate arguments. -/
theorem prepared_conditional (hc : 0 < c) (hc' : c ≤ 1/4) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (dk : Preparation C) (gain : PreparedGain C c δ) : Claim := by
  obtain ⟨q,hq⟩ := large_from C hc hc' hδ hδ'
  exact asymptotic hc hc' ⟨q,fun p hp => split_step (hq p hp) dk gain⟩

end FourTerm
