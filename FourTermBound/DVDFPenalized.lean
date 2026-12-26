module

public import FourTermBound.DVDFCylinderLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ Ω : Type} [DecidableEq α] [DecidableEq β]
  {μ : β → Measure α} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}
  {s t : Finset β} {i : β} {k q : ℕ} {C L R ε : ℝ}

namespace Peel
variable {u : Finset β} {w y z : β → α} {x : Ω} {r j : ℕ} {B M : ℝ}

def score (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α)
    (a : Ω → ℝ) (t : Finset β) (w : β → α) := amount μ ν X a t w / 2^t.card

structure Best (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α)
    (a : Ω → ℝ) (s : Finset β) (k : ℕ) (t : Finset β) (w : β → α) : Prop where
  sub : t ⊆ s
  cost : t.card ≤ k
  positive : 0 < amount μ ν X a t w
  top : ∀ u ⊆ s, u.card ≤ k → ∀ y, score μ ν X a u y ≤ score μ ν X a t w

omit [DecidableEq β] in
lemma score_empty (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α)
    (a : Ω → ℝ) (w : β → α) : score μ ν X a ∅ w = mass ν a := by
  rw [score,amount_empty,card_empty,pow_zero,div_one]

omit [DecidableEq β] in
lemma Best.large (h : Best μ ν X a s k t w) :
    mass ν a ≤ score μ ν X a t w := by
  simpa only [score_empty] using h.top ∅ (empty_subset _) (by simp) w

omit [DecidableEq β] in
lemma attain (hp : 0 < score μ ν X a t w)
    (hall : ∀ u ⊆ s, u.card ≤ k → ∀ y ∈ ν.atoms,
       score μ ν X a u (X y) ≤ score μ ν X a t w) (u : Finset β) (hu : u ⊆ s)
    (hl : u.card ≤ k) (z : β → α) :
    score μ ν X a u z ≤ score μ ν X a t w := by
  by_cases he : 0 < amount μ ν X a u z
  · obtain ⟨v,hv,h'v,_⟩ := select he
    have hz : score μ ν X a u z = score μ ν X a u (X v) := by
      rw [score,score,depend μ ν X a (t:=u) (w:=z) (y:=X v) (fun i hi => (h'v i hi).symm)]
    exact hz.le.trans (hall u hu hl v hv)
  exact (div_nonpos_of_nonpos_of_nonneg (not_lt.mp he) (show 0 ≤ (2:ℝ)^u.card by positivity)).trans hp.le

omit [DecidableEq β] in
lemma maximize (h : 0 < mass ν a) (μ : β → Measure α) (X : Ω → β → α)
    (s : Finset β) (k : ℕ) : ∃ t w, Best μ ν X a s k t w := by
  obtain ⟨x,hx,_⟩ := sum_pos_select (s:=ν.atoms) (f:=fun x => ν.mass x * a x) h
  let U := (s.powerset.filter (fun u => u.card ≤ k)) ×ˢ ν.atoms
  let F (z : Finset β × Ω) := score μ ν X a z.1 (X z.2)
  have hU u y : (u,y) ∈ U ↔ (u ⊆ s ∧ u.card ≤ k) ∧ y ∈ ν.atoms := by
    simp only [U,mem_product,mem_filter,mem_powerset]
  have ht := (hU ∅ x).mpr ⟨⟨empty_subset _,by simp⟩,hx⟩
  obtain ⟨⟨t,y⟩,hy,hh⟩ := exists_max_image U F ⟨_,ht⟩
  have h0 : 0 < F (∅,x) := by
    change 0 < score μ ν X a ∅ (X x)
    rw [score_empty]
    exact h
  have hp : 0 < score μ ν X a t (X y) := h0.trans_le (hh (∅,x) ht)
  obtain ⟨⟨hs,hk⟩,_⟩ := (hU t y).mp hy
  refine ⟨t,X y,hs,hk,?_,attain hp ?_⟩
  · rw [score,lt_div_iff₀ (by positivity),zero_mul] at hp
    exact hp
  exact fun u hu hl v hv => hh (u,v) ((hU u v).mpr ⟨⟨hu,hl⟩,hv⟩)

end Peel
end DF.Tensor
end FourTerm
