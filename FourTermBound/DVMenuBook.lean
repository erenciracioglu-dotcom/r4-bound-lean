module

public import FourTermBound.DVMenuReading
public import FourTermBound.DVMenuLower

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

namespace Menu
variable {x r H y : ℝ} {M : ℕ}


open DQ
variable {q k : ℕ}


variable {F : Test d k} {a₁ : Pt n → ℝ} {Y : Finset (Pt n → Vec d × Vec k)}


variable (hh : Budget x H b) (hf : Data F x) (hY : (Y.card:ℝ) ≤ exp H)

include hh hf hY in
lemma book_size (a : Pt n → ℝ) : ((book x H F a Y).card:ℝ) ≤ exp b := by
  have hl : (book x H F a Y).card ≤ (keys d k H).card * Y.card + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact card_image_le.trans (card_product _ _).le
  apply (Nat.cast_le.mpr hl).trans
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,add_comm]
  have ht := mul_le_mul (key_bound hh hf.horiz hf.central) hY (Nat.cast_nonneg _) (exp_pos _).le
  rw [← exp_add] at ht
  have hm := le_mul_of_one_le_right (show 0 ≤ H by linarith only [hh.large])
    (show 1 ≤ x by linarith only [hh.big])
  exact ((add_le_add_right ht 1).trans (hh.one_add_exp
    (by linarith only [hm,hh.large]))).trans
      (exp_monotone (by linarith only [hm,hh.large,hh.room]))

end Menu
end DN
end FourTerm
