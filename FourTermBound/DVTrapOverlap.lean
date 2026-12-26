module

public import FourTermBound.DVNodeIntegral

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
namespace LinearMesh
open Cubes.Hat MeasureTheory Smoothing
variable {D a x y K : ℝ} {p : ℤ → ℝ} {s : Finset ℤ}

variable {t : Finset ℤ} {u v : ℤ}

namespace Trap

def overlap (s t : Finset ℤ) (n : ℤ) := s.filter fun k => n-k ∈ t
def law (s t : Finset ℤ) (n : ℤ) :=
  ((overlap s t n).card:ℝ) / ((s.card:ℝ) * t.card)

lemma mem (n k : ℤ) : k ∈ overlap s t n ↔ k ∈ s ∧ n-k ∈ t := mem_filter

lemma change (s : Finset ℤ) (u v n : ℤ) :
    |((overlap s (Icc u v) (n+1)).card:ℝ) - (overlap s (Icc u v) n).card| ≤ 1 := by
  have h₁ : overlap s (Icc u v) (n+1) ⊆ insert (n+1-u) (overlap s (Icc u v) n) := by
    intro k hk
    simp only [mem,mem_Icc,mem_insert] at hk ⊢
    by_cases he : k = n+1-u
    · exact Or.inl he
    exact Or.inr ⟨hk.1,by omega,by omega⟩
  have h₂ : overlap s (Icc u v) n ⊆ insert (n-v) (overlap s (Icc u v) (n+1)) := by
    intro k hk
    simp only [mem,mem_Icc,mem_insert] at hk ⊢
    by_cases he : k = n-v
    · exact Or.inl he
    exact Or.inr ⟨hk.1,by omega,by omega⟩
  have h₃ := (card_le_card h₁).trans (card_insert_le _ _)
  have h₄ := (card_le_card h₂).trans (card_insert_le _ _)
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast h₄
  rw [sub_le_iff_le_add']
  exact_mod_cast h₃

lemma nn_law (s t : Finset ℤ) (n : ℤ) : 0 ≤ law s t n := by
  unfold law
  positivity

lemma off (h : ∀ x ∈ s, ∀ y ∈ t, |((x+y:ℤ):ℝ)| ≤ 2*D)
    (n : ℤ) (hn : 2*D < |(n:ℝ)|) : law s t n = 0 := by
  have he : overlap s t n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨ha,hb⟩ := (mem _ _).mp hk
    have hx := h _ ha _ hb
    rw [add_sub_cancel] at hx
    exact hn.not_ge hx
  simp [law,he]

lemma bound (hd : 0 < D) (hs : 0 < (s.card:ℝ)) (ht : D ≤ exp a*t.card) (n : ℤ) :
    D*law s t n ≤ exp a := by
  have hp := pos_of_mul_pos_right (hd.trans_le ht) (exp_pos _).le
  have hc : ((overlap s t n).card:ℝ) ≤ s.card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  rw [law,← mul_div_assoc,div_le_iff₀ (mul_pos hs hp)]
  apply (mul_le_mul_of_nonneg_left hc hd.le).trans
  exact (mul_le_mul_of_nonneg_right ht hs.le).trans_eq (by ring)

lemma step (hd : 0 < D) (hs : D ≤ exp a*s.card) (ht : D ≤ exp a*(Icc u v).card)
    (n : ℤ) :
    D^2*|law s (Icc u v) (n+1)-law s (Icc u v) n| ≤ exp (2*a) := by
  have hs' := pos_of_mul_pos_right (hd.trans_le hs) (exp_pos _).le
  have ht' := pos_of_mul_pos_right (hd.trans_le ht) (exp_pos _).le
  rw [law,law,← sub_div,abs_div,abs_of_pos (mul_pos hs' ht'),← mul_div_assoc,
    div_le_iff₀ (mul_pos hs' ht')]
  apply (mul_le_of_le_one_right (sq_nonneg _) (change s u v n)).trans
  rw [pow_two,two_mul,exp_add]
  exact (mul_le_mul hs ht hd.le (hd.trans_le hs).le).trans_eq (by ring)

end Trap
end LinearMesh
end FiberSum
end FourTerm
