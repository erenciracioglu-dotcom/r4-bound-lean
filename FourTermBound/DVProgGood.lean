module

public import FourTermBound.DVProgCounts
public import FourTermBound.DVProgRatios
public import FourTermBound.DVProgProper
public import FourTermBound.DVMeshWindow

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

attribute [local irreducible] npowRec

structure Good (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ) (b : ℝ) : Prop where
  large : 100 ≤ b
  dims : (I.n:ℝ) ≤ b
  rank : (d:ℝ) ≤ b^125
  pos : ∀ i, 0 < M i
  proper : Proper I V M
  dense : exp (-(b^170)) * Fintype.card (Padded I) ≤ (box M 1).card

lemma Good.dim (h : Good I V M b) : ((d+I.n:ℕ):ℝ) ≤ b^126 :=
  sides h.large h.rank h.dims

lemma Good.ratio (h : Good I V M b) :
    |vol (boxMat I V)| ≤ exp (b^175) * ∏ i, weight I M i := by
  have ht := h.dense.trans (count_cap h.pos)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at ht
  rw [← size,volume,one_div,inv_pow,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (10:ℝ)^I.n)).trans
  have hp : 0 ≤ ∏ i, (M i:ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_right (loss h.large h.rank h.dims) hp)
  exact le_of_eq (by ring)

lemma Good.basis (h : Good I V M b) :
    ∃ Y ω, Full (boxMat I V) (weight I M) Y ω (depth b) :=
  h.proper.build h.pos _ (enough h.large h.dim)

def shell (M : Fin d → ℕ) (b : ℝ) := box M (1+slack b) \ box M 1

lemma Good.shell (h : Good I V M b) :
    ((shell M b).card:ℝ) ≤ exp (-(b^175)) * Fintype.card (Padded I) := by
  have hp := h.large
  have hd : (d:ℝ) ≤ b^126 := h.rank.trans
    (pow_le_pow_right₀ (by linarith only [hp]) (by decide))
  have ht := box_mono (M:=M) (show (1:ℝ) ≤ 1+slack b from le_add_of_nonneg_right (slack_pos b).le)
  rw [Progression.shell,card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)]
  have hu := (outer_count M (slack_pos b).le).trans (mul_le_mul_of_nonneg_right
    (edge hp hd) (Nat.cast_nonneg _))
  have hv : ((box M 1).card:ℝ) ≤ Fintype.card (Padded I) :=
    by exact_mod_cast h.proper.card (by norm_num : (1:ℝ) ≤ 8)
  linarith only [hu,mul_le_mul_of_nonneg_left hv (exp_pos (-(b^175))).le]

end DG.Progression
end FourTerm
