module

public import FourTermBound.DVDHMotion

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}


open Stretch CX
variable {V : Progressions J.n} {x : Fin J.n → ℕ} {z z' : Pt J.n}
  (hh : Budget b H r) (hv : DI.Slice b J V)
  (L : Plan V q (pieces H))

include hh in
lemma mode_piece (hn : (J.n:ℝ) ≤ b)
    (f : Pt J.n → ℝ) (g : (Fin J.n → ℕ) → Pt J.n → ℝ)
    (hf : ∀ y ∈ V.support, f y ≤ 2)
    (he : ∀ j ∈ L.starts, ∀ y ∈ (L.piece j).support, f y ≤ g j y + DI.threshold b/16)
    (hs : DI.threshold b < avg V.support f) :
    ∃ j ∈ L.starts, DI.threshold b/4 ≤ avg (L.piece j).support (g j) := by
  have hp : 0 < DI.threshold b := exp_pos _
  have ht := L.sample (by positivity : 0 ≤ DI.threshold b/16) f g hf he
  have hl : DI.threshold b/4 < avg V.support f - 2*(J.n:ℝ)/pieces H - DI.threshold b/16 := by
    linarith only [hs,hh.loss hn,hp]
  by_contra! hc
  have hv' : 0 < (V.support.card:ℝ) := by exact_mod_cast card_pos.mpr V.present
  apply (mul_lt_mul_of_pos_left hl hv').not_ge
  apply ht.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right L.total (by positivity : 0 ≤ DI.threshold b/4))
  rw [sum_mul]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hc j hj).le (Nat.cast_nonneg _)


end DH
end FourTerm
