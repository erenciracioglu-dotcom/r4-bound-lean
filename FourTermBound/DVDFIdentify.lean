module

public import FourTermBound.DVDFExactRows
public import FourTermBound.DVDFValueShift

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

variable [Fintype κ] [DecidableEq κ] {u : κ → β} {i : β} {x : Ω} {q : Ξ}

lemma Lists.evaluate (h : Lists P) (a : Ω → ℝ) (b : Ξ → ℝ) :
    P.pairing a b = mass P.n (fun A => b A * mass P.m (fun z =>
      a z * ∑ t ∈ shortSets P.s P.r, P.inside t (P.X z) (P.Y A))) := by
  rw [h.pair]
  simp only [localTerm,inside,mul_sum,mass_sum]
  apply sum_congr rfl
  intro t _
  simp only [← weight_move]
  rw [swap_mass]
  exact equality _ fun A _ => equality _ fun z _ => mul_left_comm _ _ _

end Link
end DF.Tensor
end FourTerm
