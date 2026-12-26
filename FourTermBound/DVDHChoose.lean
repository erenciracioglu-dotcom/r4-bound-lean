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

lemma reduced (hb : 100 ≤ b) : DI.threshold b ≤ exp (-b) :=
  exp_monotone (neg_le_neg (le_self_pow₀ (by linarith only [hb]) (by decide)))

include hh in
lemma choose_piece (hn : (J.n:ℝ) ≤ b)
    (f : Pt J.n → ℝ) (g : (Fin J.n → ℕ) → Pt J.n → ℝ)
    (hf : ∀ y ∈ V.support, f y ≤ 2)
    (he : ∀ j ∈ L.starts, ∀ y ∈ (L.piece j).support, f y ≤ g j y + DI.threshold b/16)
    (hs : 98*exp (-b)/100 < avg V.support f) :
    ∃ j ∈ L.starts, exp (-b)/4 ≤ avg (L.piece j).support (g j) := by
  have hp : 0 < DI.threshold b := exp_pos _
  have ht := L.sample (by positivity : 0 ≤ DI.threshold b/16) f g hf he
  have hl : exp (-b)/4 < avg V.support f - 2*(J.n:ℝ)/pieces H - DI.threshold b/16 := by
    linarith only [hs,hh.loss hn,reduced hh.big,hp]
  by_contra! hc
  have hv' : 0 < (V.support.card:ℝ) := by exact_mod_cast card_pos.mpr V.present
  apply (mul_lt_mul_of_pos_left hl hv').not_ge
  apply ht.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right L.total (by positivity : 0 ≤ exp (-b)/4))
  rw [sum_mul]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hc j hj).le (Nat.cast_nonneg _)

def whole (J : Box) : Progressions J.n where
  step := 1
  positive := Nat.zero_lt_one
  base := 0
  len := J.H
  nonempty := J.pos

lemma whole_support (J : Box) : (whole J).support = J.sites := by
  rw [← Progressions.image_point]
  have he : (whole J).point = id := by ext; simp [Progressions.point,whole]
  rw [he,image_id]
  rfl

lemma whole_slice (hb : 100 ≤ b) (J : Box) : DI.Slice b J (whole J) := by
  refine ⟨by rw [whole_support],?_,fun i => ?_⟩
  · simp only [whole,Nat.cast_one]
    exact one_le_exp (by linarith only [hb])
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith only [hb]))

end DH
end FourTerm
