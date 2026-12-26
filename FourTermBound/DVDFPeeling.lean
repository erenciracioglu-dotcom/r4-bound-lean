module

public import FourTermBound.DVDFBestPiece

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

def admissible (ν : Measure Ω) (a : Ω → ℝ) := ∀ x ∈ ν.atoms, 0 ≤ a x ∧ a x ≤ 1

/-- After fixing these labels, the normalized residual has all the required
marginals on the complement. -/
structure Piece (μ : β → Measure α) (ν : Measure Ω)
    (X : Ω → β → α) (s : Finset β) (B : ℝ) (a : Ω → ℝ)
    (t : Finset β) (w : β → α) : Prop where
  weight : admissible ν a
  sub : t ⊆ s
  cost : t.card ≤ ⌈100*B⌉₊
  hit : ∃ x ∈ ν.atoms, agrees X t w x ∧ 0 < a x
  large : exp (-(20*B)) < amount μ ν X a t w
  upper : amount μ ν X a t w ≤ 2
  local_bound : Small μ (restricted ν μ X t w) X
    (fun x => a x/amount μ ν X a t w) (s \ t) ⌈100*B⌉₊

lemma choose (hb : 100 ≤ B) (hc : Capped μ ν X s (2*⌈100*B⌉₊))
    (ha : admissible ν a) (hm : exp (-(20*B)) < mass ν a) :
    ∃ t w, Piece μ ν X s B a t w := by
  obtain ⟨t,w,h⟩ := maximize ((exp_pos _).trans hm) μ X s (2*⌈100*B⌉₊)
  have ht := h.few hb hm hc (fun x hx => (ha x hx).2)
  exact ⟨t,w,ha,h.sub,ht,select h.positive,hm.trans_le h.big,
    hc.cap (fun x hx => (ha x hx).2) h.sub h.cost w,
    h.small (by omega) (fun x hx => (ha x hx).1)⟩

inductive Removal (μ : β → Measure α) (ν : Measure Ω)
    (X : Ω → β → α) (s : Finset β) (B : ℝ) : (Ω → ℝ) → Prop where
  | stop {a : Ω → ℝ} (ha : admissible ν a) (hm : mass ν a ≤ exp (-(20*B))) : Removal μ ν X s B a
  | next {a : Ω → ℝ} {t : Finset β} {w : β → α} (h : Piece μ ν X s B a t w)
      (resume : Removal μ ν X s B (left X a t w)) : Removal μ ν X s B a

theorem peel (hb : 100 ≤ B) (hc : Capped μ ν X s (2*⌈100*B⌉₊))
    {a : Ω → ℝ} (ha : admissible ν a) : Removal μ ν X s B a := by
  by_cases hm : mass ν a ≤ exp (-(20*B))
  · exact .stop ha hm
  obtain ⟨t,w,h⟩ := choose hb hc ha (lt_of_not_ge hm)
  exact .next h (peel hb hc (stays ha X t w))
termination_by (live ν a).card
decreasing_by exact shrinks ((exp_pos _).trans h.large)

omit [DecidableEq β] [DecidableEq α] in
lemma split_mass (X : Ω → β → α) (a : Ω → ℝ) (ν : Measure Ω)
    (t : Finset β) (w : β → α) :
    mass ν a = mass ν (part X a t w) + mass ν (left X a t w) := by
  simp only [mass,← sum_add_distrib,← mul_add,← separate]

theorem Removal.bound (h : Removal μ ν X s B a) {J : (Ω → ℝ) → ℝ}
    (hc : 0 ≤ C) (hs : ∀ a t w, J a = J (part X a t w) + J (left X a t w))
    (hr : ∀ a, admissible ν a → mass ν a ≤ exp (-(20*B)) → J a ≤ R)
    (hk : ∀ a t w, Piece μ ν X s B a t w → J (part X a t w) ≤ C*mass ν (part X a t w)) :
    J a ≤ C*mass ν a + R := by
  induction h with
  | @stop a ha hm =>
    have hp : 0 ≤ mass ν a := sum_nonneg fun x hx =>
      mul_nonneg (ν.pos x hx) (ha x hx).1
    exact (hr _ ha hm).trans (le_add_of_nonneg_left (mul_nonneg hc hp))
  | @next a t w h _ ih =>
    rw [hs a t w,split_mass X a ν t w]
    linarith only [hk _ _ _ h,ih]

end Peel
end DF.Tensor
end FourTerm
