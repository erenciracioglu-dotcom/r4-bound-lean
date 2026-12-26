module

public import FourTermBound.DVDAInside
public import FourTermBound.DVDATheorem
public import FourTermBound.DVXSharpBox
public import FourTermBound.DVXSharpJoint

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

open scoped Pointwise
namespace DG.Model
open Derivatives
variable {I : Box} {t b : ℝ} {k d m n : ℕ} {f : Padded I → ℂ}
  {A U : Finset (Padded I × Padded I)}

variable {S T : Finset (PairInt I.n)} {p q : PairInt I.n}

open Matrix Progression
attribute [local instance 2100] classicalPad
attribute [local irreducible] npowRec
variable {D : ℕ} {V R : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ}
  {W : Padded I → ℝ}

/-- Rank of the progression of the inverse estimate before rounding:
a constant times `b^120`. -/
def sharpRank (b : ℝ) := 10^525*(DA.Price.level b)^3 + 1

/-- Logarithmic size loss of the progression of the inverse estimate
before rounding: of order `b^160 * log b`. -/
def sharpLoss (b : ℝ) :=
  10^540*(DA.Price.level b)^4*log (DA.Price.a b) + b^123 + 32000*b^40

theorem IntegerSet.sharp (h : IntegerSet I (fun x => W x) (b^40) A S) (hb : 100 ≤ b)
    (hi : (I.n:ℝ) ≤ b) (hw : ∀ x, |W x| ≤ 1) (he : InFour S b V R M)
    {ρ κ : ℝ} (hρ : (d:ℝ) ≤ ρ) (hκ : (S.card:ℝ) ≤ exp κ*(box M 1).card) :
    ∃ (c : Pt I.n) (Q : _root_.FourTerm.Quad d), Good I V (twice M) b ∧
      exp (-(κ + 32000*b^40))*Fintype.card (Padded I) ≤ (box (twice M) 1).card ∧
      exp (-(κ + 32000*b^40 + 3*b^44 + 9*ρ))*Fintype.card (Padded I) ≤
        ‖total I V (twice M) c Q W‖ := by
  have hs := h.strong hb hi he
  have hκ' : exp (-(κ + 32000*b^40))*Fintype.card (Padded I) ≤ (box M 1).card := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    apply h.many.trans
    apply (mul_le_mul_of_nonneg_left hκ (exp_pos _).le).trans_eq
    rw [← mul_assoc,← exp_add,add_comm]
  obtain ⟨c,Q,hq⟩ := hs.joint_sharp (R:=R) hw h.base
    (fun v hv => h.inside.diff (he.inside v (box_mono (by norm_num) hv))) hρ hκ'
  refine ⟨c,Q,hs.good,?_,hq⟩
  rw [twice_one]
  exact hκ'.trans (Nat.cast_le.mpr (card_le_card (box_mono (by norm_num))))

/-- The inverse theorem on the padded group with its rank, density and
correlation before rounding, for a progression that also satisfies `Good`. -/
theorem sharp_found (hD : (10:ℝ)^600 ≤ b) (hi : (I.n:ℝ) ≤ b) (hw : ∀ x, |W x| ≤ 1)
    (hc : exp (-(b^40)) ≤ (pairing I).cube (fun x => W x)) :
    ∃ (d : ℕ) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ) (c : Pt I.n)
        (Q : _root_.FourTerm.Quad d),
      Good I V M b ∧ (d:ℝ) ≤ sharpRank b ∧
      exp (-(sharpLoss b))*Fintype.card (Padded I) ≤ (box M 1).card ∧
      exp (-(sharpLoss b + 3*b^44 + 9*sharpRank b))*Fintype.card (Padded I) ≤
        ‖total I V M c Q W‖ := by
  have hb : 100 ≤ b := le_trans (by norm_num) hD
  have hf (x) : ‖(W x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hw x
  obtain ⟨A,S,hs⟩ := model hf (hb.trans (rank_base hb)) (hi.trans (rank_base hb)) hc
  obtain ⟨d,V,R,M,he,hr,hz⟩ := DA.Model.integer_box_sharp hD hs.nonempty hs.sum
  obtain ⟨c,Q,hg,hd,hq⟩ := hs.sharp hb hi hw he hr hz
  exact ⟨d,V,twice M,c,Q,hg,hr,hd,hq⟩

end DG.Model
end FourTerm
