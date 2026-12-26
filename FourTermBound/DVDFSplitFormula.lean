module

public import FourTermBound.DVDFSplitAtom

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

variable {s u : Finset β} {i : β}

theorem Lists.atom_formula (h : Lists P) (hm : ∀ i, Full (P.μ i)) (hn : ∀ i, Full (P.ν i))
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms)
    (ht : t ⊆ P.s) (a : Ω → ℝ) (b : Ξ → ℝ) :
    P.pairing (part P.X a t w) (part P.Y b t y) =
      (prob P.μ t w*prob P.ν t y) *
        ∑ u ∈ t.powerset, P.inside u w y * (P.cut t w y).shifted a b u.card := by
  rw [h.pair,split_sum ht,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [shifted,mul_sum,mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [show (P.cut t w y).r = P.r from rfl]
  by_cases hk : u.card+s.card ≤ P.r
  · rw [ite_eq_left hk,ite_eq_left hk]
    exact part_term P hm hn hw hy (mem_powerset.mp hu) (mem_short.mp hs).1 a b
  rw [ite_eq_right hk,ite_eq_right hk,mul_zero,mul_zero]


end Link
end DF.Tensor
end FourTerm
