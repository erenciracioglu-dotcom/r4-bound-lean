module

public import FourTermBound.DVDFMixAll
public import FourTermBound.DVDFSmallOrders
public import FourTermBound.DVDFLargeOrder

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype κ] [DecidableEq κ] [Fintype β]
  {μ : β → Measure α} {ν : β → Measure δ} {K : β → δ → Measure α}
  {m : Measure Ω} {n : Measure Ξ} {X : Ω → β → α} {Y : Ξ → β → δ}
  {a : Ω → ℝ} {b : Ξ → ℝ} {s : Finset β} {B c : ℝ} {k : ℕ}
  {H : (κ → β) → Prop} {v : κ → β}

omit [Fintype β] [DecidableEq β] in
lemma centered_slot (h : ∀ i, Full (μ i)) (m : Measure Ω) (X : Ω → β → α)
    (a : Ω → ℝ) (v : κ → β) (j : κ) :
    one (μ ∘ v) j (coeff μ m X a v) = fun _ => 0 := by
  ext z
  exact coeff_center (μ:=μ ∘ v) (fun _ => h _) injective_id m (fun x => X x ∘ v) a j z

def term (μ : β → Measure α) (ν : β → Measure δ) (K : β → δ → Measure α)
    (m : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (n : Measure Ξ) (Y : Ξ → β → δ) (b : Ξ → ℝ)
    (z : β → α) (y : β → δ) (v : κ → β) :=
  total (ν ∘ v) univ (fun u =>
    mix (K ∘ v) univ (coeff μ m X a v) (z ∘ v) u * coeff ν n Y b v u) (y ∘ v)

def energy (μ : β → Measure α) (m : Measure Ω) (X : Ω → β → α)
    (a : Ω → ℝ) (z : β → α) (v : κ → β) :=
  total (μ ∘ v) univ (fun u => coeff μ m X a v u ^ 2) (z ∘ v)

omit [Fintype β] [DecidableEq β] in
lemma term_bound (h : ∀ i, Full (μ i)) (hp : 0 < c)
    (hk : ∀ j, Contracts (μ (v j)) (ν (v j)) (K (v j)) c)
    (m : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (n : Measure Ξ) (Y : Ξ → β → δ) (b : Ξ → ℝ)
    (z : β → α) (y : β → δ) :
    |term μ ν K m X a n Y b z y v| ≤
      c^Fintype.card κ*(energy μ m X a z v+energy ν n Y b y v)/2 := by
  have hh := paired (ν:=ν ∘ v) (K:=K ∘ v) (s:=univ)
    (fun j _ => centered_slot h m X a v j) (fun j _ => hk j) hp
    (z ∘ v) (y ∘ v) (coeff ν n Y b v)
  rw [card_univ] at hh
  exact hh

theorem low_pair (hm : Accuracy μ m X B) (hn : Accuracy ν n Y B)
    (hk : (k:ℝ) ≤ B^2) (z : β → α) (y : β → δ)
    (hs : Small μ m X a s k) (ha : ∀ x ∈ m.atoms, |a x| ≤ exp (B^2))
    (ht : Small ν n Y b s k) (hb : ∀ x ∈ n.atoms, |b x| ≤ exp (B^2))
    (hc : ∀ i ∈ s, Contracts (μ i) (ν i) (K i) ((B^16)⁻¹))
    (he : Fintype.card κ = k) (hH : legal s H) :
    ∑ v, |if H v then term μ ν K m X a n Y b z y v else 0| ≤ damping B ^ k := by
  have hB := hm.large
  apply damp_level _ _ _ _ _ (hm.level hk z hs ha he hH) (hn.level hk y ht hb he hH)
  intro v _
  by_cases hv : H v
  · simp only [ite_eq_left hv]
    rw [← he]
    exact term_bound hm.full (by positivity) (fun j => hc _ ((hH v hv).2 j)) m X a n Y b z y
  simp [hv]

end DF.Tensor
end FourTerm
