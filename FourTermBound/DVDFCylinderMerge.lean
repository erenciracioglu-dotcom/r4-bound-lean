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

def both (t : Finset β) (w y : β → α) (i : β) := if i ∈ t then w i else y i

lemma merge (hu : u ⊆ s \ t) (μ : β → Measure α) (X : Ω → β → α)
    (w y : β → α) (x : Ω) :
    cylinder μ X (t ∪ u) (both t w y) x =
      cylinder μ X t w x * cylinder μ X u y x := by
  have hd : Disjoint t u := disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (hu hj)).2 hi
  unfold cylinder
  rw [prod_union hd]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [both,ite_eq_left hi]
  exact prod_congr rfl fun i hi => by rw [both,ite_eq_right (mem_sdiff.mp (hu hi)).2]

lemma combined (hu : u ⊆ s \ t) (μ : β → Measure α) (ν : Measure Ω)
    (X : Ω → β → α) (a : Ω → ℝ) (w y : β → α) :
    amount μ ν X a (t ∪ u) (both t w y) =
      amount μ (restricted ν μ X t w) X a u y := by
  simp only [exact_amount,mass,restricted,merge hu]
  exact sum_congr rfl fun x _ => by ring

omit [DecidableEq β] in
lemma divide (μ : β → Measure α) (ν : Measure Ω)
    (X : Ω → β → α) (a : Ω → ℝ) (w : β → α) (M : ℝ) :
    amount μ ν X (fun x => a x/M) t w = amount μ ν X a t w / M := by
  simp only [amount,div_eq_inv_mul,weight_move]

def Capped (μ : β → Measure α) (ν : Measure Ω)
    (X : Ω → β → α) (s : Finset β) (k : ℕ) :=
  ∀ t ⊆ s, t.card ≤ k → ∀ w, mass ν (cylinder μ X t w) ≤ 2

omit [DecidableEq β] in
lemma Capped.cap (hc : Capped μ ν X s k)
    (ha : ∀ x ∈ ν.atoms, a x ≤ 1) (ht : t ⊆ s) (hk : t.card ≤ k) (w : β → α) :
    amount μ ν X a t w ≤ 2 := by
  rw [exact_amount]
  apply le_trans _ (hc t ht hk w)
  exact mass_le ν fun x hx => mul_le_of_le_one_left
    (prod_nonneg fun _ _ => spike_pos _ _ _) (ha x hx)

end Peel
end DF.Tensor
end FourTerm
