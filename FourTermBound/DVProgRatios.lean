module

public import FourTermBound.DVMeshRamp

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

lemma inflate (hs : 0 ≤ s) (hd : 2*d*s ≤ 1) : (1+s)^d ≤ 1+2*d*s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ] at hd ⊢
    rw [pow_succ]
    have h : 2*d*s ≤ 1 := by linarith only [hs,hd]
    apply (mul_le_mul_of_nonneg_right (ih h) (add_nonneg zero_le_one hs)).trans
    linarith only [mul_le_mul_of_nonneg_right h hs]

lemma thin (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b^126) :
    2*d*slack b ≤ exp (-(b^175)) := by
  have h0 : 1 ≤ b := by linarith only [hb]
  have ht : 2*(d:ℝ) ≤ exp (b^128) := by
    linarith only [step hb (by decide : 126 < 128),add_one_le_exp (b^128),
      hd, Nat.cast_nonneg (α:=ℝ) d]
  apply (mul_le_mul_of_nonneg_right ht (slack_pos _).le).trans
  rw [slack,← exp_add,exp_le_exp]
  linarith only [step hb (by decide : 128 < 180),step hb (by decide : 175 < 180),
    one_le_pow₀ h0 (n:=180)]

lemma edge (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b^126) :
    (1+slack b)^d ≤ 1+exp (-(b^175)) := by
  have h0 : 0 ≤ b := by linarith only [hb]
  have ht := thin hb hd
  apply (inflate (slack_pos _).le (ht.trans _)).trans (add_le_add le_rfl ht)
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma sides (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b^125) (hn : (n:ℝ) ≤ b) :
    ((d+n:ℕ):ℝ) ≤ b^126 := by
  rw [Nat.cast_add]
  have hp : b ≤ b^125 := le_self_pow₀ (by linarith only [hb]) (by decide)
  linarith only [hd,hn,hp,hb,step hb (by decide : 125 < 126)]

lemma loss (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b^125) (hn : (n:ℝ) ≤ b) :
    exp (b^170) * 3^d * 10^n ≤ exp (b^175) := by
  have hp : 1 ≤ b := by linarith only [hb]
  have ha : (3:ℝ)^d ≤ exp ((d:ℝ)*3) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 3]) _
  have he : (10:ℝ)^n ≤ exp ((n:ℝ)*10) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 10]) _
  apply (mul_le_mul (mul_le_mul_of_nonneg_left ha (exp_pos (b^170)).le) he
    (by positivity) (by positivity)).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [hd,hn,step hb (by decide : 170 < 175),pow_le_pow_right₀ hp
    (by decide : 125 ≤ 170),le_self_pow₀ hp (by decide : 170 ≠ 0),hp]

end DG.Progression
end FourTerm
