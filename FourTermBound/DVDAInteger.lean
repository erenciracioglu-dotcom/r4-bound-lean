module

public import FourTermBound.DVDGCharacters
public import FourTermBound.DVDAPlaced

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped Pointwise
namespace DG.Model
open Derivatives
variable {I : Box} {t b : ℝ} {k d m n : ℕ} {f : Padded I → ℂ}
  {A U : Finset (Padded I × Padded I)}

variable {S T : Finset (PairInt I.n)} {p q : PairInt I.n}

attribute [local instance 2100] classicalPad

structure IntegerSet (I : Box) (f : Padded I → ℂ) (t : ℝ)
    (A : Finset (Padded I × Padded I)) (S : Finset (PairInt I.n)) : Prop where
  base : Core (pairing I) f t A
  local' : Local I S
  inside : Placed I S A
  many : (Fintype.card (Padded I):ℝ) ≤ exp (32000*t)*S.card

lemma IntegerSet.nonempty (h : IntegerSet I f t A S) : S.Nonempty := by
  by_contra hh
  have he := h.many
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,mul_zero] at he
  exact (not_le_of_gt (by exact_mod_cast Fintype.card_pos :
    (0:ℝ) < Fintype.card (Padded I))) he

lemma IntegerSet.sum (h : IntegerSet I f t A S) :
    ((S+S).card:ℝ) ≤ exp (33000*t)*S.card := by
  apply (Nat.cast_le.mpr (h.inside.count h.local')).trans
  apply h.base.double.trans
  apply (mul_le_mul_of_nonneg_left h.many (exp_pos _).le).trans
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_monotone (by linarith only [h.base.large]))
    (Nat.cast_nonneg _)

lemma IntegerSet.proper (h : IntegerSet I f t A S)
    (hp : p ∈ 2 • S - 2 • S) (hq : q ∈ 2 • S - 2 • S)
    (he : pad I p.1 = pad I q.1) : p = q :=
  h.inside.unique h.local' h.base.vertical_free hp hq he

theorem model (hf : ∀ x, ‖f x‖ ≤ 1) (ht : 100 ≤ t) (hi : (I.n:ℝ) ≤ t)
    (hc : exp (-t) ≤ (pairing I).cube f) :
    ∃ A S, IntegerSet I f t A S := by
  obtain ⟨A,hA⟩ := core hf ht hc
  obtain ⟨U,hs,_,hu,hb⟩ := large_part (tile I) hA.nonempty
  refine ⟨A,_,hA,local_rep hu,placed hs,?_⟩
  rw [size]
  have hh : (A.card:ℝ) ≤ U.card * (Fintype.card
    ((Fin I.n → Fin 4) × (Fin I.n → Fin 4)):ℝ) := by exact_mod_cast hb
  apply hA.size.trans
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (tile_cost hi) (Nat.cast_nonneg U.card))) (exp_pos _).le).trans
  rw [mul_comm (U.card:ℝ),← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_monotone (by linarith only [ht])) (Nat.cast_nonneg _)

end DG.Model
end FourTerm
