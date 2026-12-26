module

public import FourTermBound.DVDEBudget
public import FourTermBound.DVDECells

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}

structure Setting (I : Box) (b : ℝ) : Prop where
  base : 100000000 ≤ b
  dim : (I.n:ℝ) ≤ b
  length : I.Long (b^35)

structure Window (b : ℝ) (D t : ℕ) : Prop where
  pos : 0 < D
  cost : (D:ℝ) ≤ exp (((t:ℝ)+1)*b^6)
  time : t ≤ depth b

variable (h : Setting I b)

lemma Window.start (hd : 0 < D) (hc : (D:ℝ) ≤ exp (b^6)) : Window b D 0 :=
  ⟨hd,by simpa only [Nat.cast_zero,zero_add,one_mul] using hc,Nat.zero_le _⟩

lemma Window.next (hw : Window b D t) (ht : t < depth b) (hp : 0 < q)
    (hc : (q:ℝ) ≤ exp (b^6)) : Window b (D*q) (t+1) := by
  refine ⟨Nat.mul_pos hw.pos hp,?_,ht⟩
  rw [Nat.cast_mul]
  apply (mul_le_mul hw.cost hc (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,Nat.cast_add,Nat.cast_one]
  linarith

lemma Window.total (hw : Window b D t) (hb : 100000000 ≤ b) :
    (D:ℝ) ≤ exp (b^34) := by
  apply hw.cost.trans
  apply exp_monotone
  apply le_trans _ (accumulated hb)
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hw.time) _) (by positivity)

include h
lemma Setting.ratio (hd : (D:ℝ) ≤ exp (b^34)) (i : Fin I.n) :
    (D:ℝ)*exp (20*b^21) ≤ I.H i := by
  have hp : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  apply (mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans
  rw [← exp_add,← le_log_iff_exp_le hp]
  linarith only [h.length i,room h.base (by decide : 21 < 34),room h.base
    (by decide : 34 < 35),basic h.base (by decide : 0 < 21),h.base]

lemma Setting.relative (hd : (D:ℝ) ≤ exp (b^34)) (i : Fin I.n) :
    (D:ℝ) ≤ exp (-(10*b^21))*I.H i := by
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  apply le_trans _ (h.ratio hd i)
  exact mul_le_mul_of_nonneg_left
    (exp_monotone (by linarith only [h.base,basic h.base (by decide : 0 < 21)]))
    (Nat.cast_nonneg _)

lemma Setting.side (hv : LongPart I V) (hd : (V.step:ℝ) ≤ exp (b^34)) :
    V.box.Long (10*b^21) := by
  intro i
  change 10*b^21 ≤ log (V.len i)
  have hp : (0:ℝ) < V.step := by exact_mod_cast V.positive
  have he : (0:ℝ) < V.len i := by exact_mod_cast V.nonempty i
  rw [le_log_iff_exp_le he]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(V.step:ℝ))
  apply le_trans _ ((h.ratio hd i).trans (hv i))
  have ht : 2 ≤ exp (10*b^21) := by
    linarith only [add_one_le_exp (10*b^21),basic h.base (by decide : 0 < 21),h.base]
  rw [show 20*b^21 = 10*b^21+10*b^21 by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ (V.step:ℝ)*exp (10*b^21))]

lemma Setting.eight (hv : LongPart I V) (hd : (V.step:ℝ) ≤ exp (b^34)) (i : Fin I.n) :
    8 ≤ V.len i := by
  have he : (0:ℝ) < V.len i := by exact_mod_cast V.nonempty i
  have hh : exp (10*b^21) ≤ V.len i := (le_log_iff_exp_le he).mp (h.side hv hd i)
  have ha : 8 ≤ (V.len i:ℝ) := by
    linarith only [hh,add_one_le_exp (10*b^21),basic h.base (by decide : 0 < 21),h.base]
  exact_mod_cast ha

end Branch

end DE
end FourTerm
