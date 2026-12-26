module

public import FourTermBound.DVDFPairOrder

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
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

namespace Link
variable {P : Link Ω Ξ β α δ}

open Peel
variable {t : Finset β} {w : β → α} {y : β → δ} {j : ℕ} {l v : ℝ}

def shortSets (s : Finset β) (r : ℕ) := s.powerset.filter fun t => t.card ≤ r

omit [DecidableEq β] [Fintype β] in
lemma mem_short {s t : Finset β} {r : ℕ} : t ∈ shortSets s r ↔ t ⊆ s ∧ t.card ≤ r := by
  rw [shortSets,mem_filter,mem_powerset]

omit [DecidableEq β] [Fintype β] in
lemma by_size (s : Finset β) (r : ℕ) (f : Finset β → ℝ) :
    ∑ t ∈ shortSets s r, f t = ∑ k ∈ range (r+1), ∑ t ∈ powersetCard k s, f t := by
  have he (t) (ht : t ∈ shortSets s r) : t.card ∈ range (r+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_short.mp ht).2)
  rw [← sum_fiberwise_of_maps_to he f]
  apply sum_congr rfl
  intro k hk
  have hh : (shortSets s r).filter (fun t => t.card = k) = powersetCard k s := by
    ext t
    rw [mem_filter,mem_short,mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,h.2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk))⟩,h.2⟩⟩
  rw [hh]

theorem Lists.pair (h : Lists P) (a : Ω → ℝ) (b : Ξ → ℝ) :
    P.pairing a b = ∑ t ∈ shortSets P.s P.r, P.localTerm t a b := by
  rw [by_size P.s P.r (fun t => P.localTerm t a b),sum_range_succ',
    powersetCard_zero,sum_singleton,local_empty,add_comm,pairing,rest]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => h.order a b _ id rfl)

lemma Lists.path_add (h : Lists P) (a : Ω → ℝ) (b b' : Ξ → ℝ) :
    P.pairing a (fun q => b q+b' q) = P.pairing a b + P.pairing a b' := by
  rw [h.pair,h.pair,h.pair]
  simp only [localTerm,mass,add_mul,mul_add,sum_add_distrib]

lemma Lists.site_add (h : Lists P) (a a' : Ω → ℝ) (b : Ξ → ℝ) :
    P.pairing (fun x => a x+a' x) b = P.pairing a b + P.pairing a' b := by
  rw [h.pair,h.pair,h.pair]
  simp only [localTerm,mass,add_mul,mul_add,sum_add_distrib]

lemma Lists.split_path (h : Lists P) (a d : Ω → ℝ) (b : Ξ → ℝ) (c l : ℝ)
    (t : Finset β) (y : β → δ) :
    P.compare a d b c l = P.compare a d (part P.Y b t y) c l +
      P.compare a d (left P.Y b t y) c l := by
  unfold compare
  rw [show b = fun q => part P.Y b t y q + left P.Y b t y q from funext (Peel.separate P.Y b t y)]
  rw [h.path_add,h.path_add]
  simp only [← Peel.separate]
  ring


end Link
end DF.Tensor
end FourTerm
