module

public import FourTermBound.DVDEReadArgs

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

open DH Smoothing
variable {G : Law d 1} {E A K p e f M N : Vec d}

variable {X : Pt I.n → Vec d} {Z : Pt I.n → ℝ}

variable {g : Orbit I.n d k}

open Control
namespace Pieces
variable (C : Pieces I G X Z L) {z w : Pt I.n} {p' : Vec d}

variable {B : ℕ}

lemma space_close (hl : 100 ≤ L) (hz : Sized I (exp L) z) (hw : Sized I (exp L) w)
    (h : Together (space I L) (exp (-(100*L))) z w) :
    Sized I (exp (-(90*L))) (z-w) := by
  intro i
  let v : ℝ := 8*exp L*I.H i
  have hp : (0:ℝ) < I.H i := by exact_mod_cast I.pos i
  have hv : 0 < v := by unfold v; positivity
  have hsmall : exp (-(100*L)) ≤ 1/4 :=
    (exp_monotone (by linarith only [hl] : -(100*L) ≤ -(80*L))).trans (Price.small hl)
  have he : ModSmall 1 (exp (-(100*L))) ((z i:ℝ)/v - (w i:ℝ)/v) :=
    h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := he
  rw [Nat.cast_one,one_mul,← sub_div] at hj
  have h₁ : |((z i:ℝ) - w i)/v| ≤ 1/4 := by
    rw [abs_div,abs_of_pos hv,div_le_iff₀ hv]
    dsimp only [v]
    exact (abs_sub _ _).trans ((add_le_add (hz i) (hw i)).trans (by linarith))
  have h₂ : j = 0 := by
    have h₃ := nearest_eq ((hj.trans hsmall).trans_lt (by norm_num))
    have h₄ := nearest_eq (x:=((z i:ℝ)-w i)/v) (j:=0)
      (by rw [Int.cast_zero,sub_zero]; linarith only [h₁])
    exact h₃.symm.trans h₄
  rw [h₂,Int.cast_zero,sub_zero,abs_div,abs_of_pos hv,div_le_iff₀ hv] at hj
  rw [Pi.sub_apply,Int.cast_sub]
  apply hj.trans
  rw [show exp (-(100*L))*v = 8*(exp (-(100*L))*exp L)*(I.H i:ℝ) by unfold v; ring]
  apply mul_le_mul_of_nonneg_right _ hp.le
  apply (mul_le_mul_of_nonneg_right (Price.num hl (by norm_num : (8:ℝ) ≤ 100))
    (by positivity)).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [hl]

lemma slot (hl : 100 ≤ L) (h : (B:ℝ) ≤ exp (5*L)) :
    B*exp (-(100*L)) ≤ exp (-(80*L)) := by
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [hl]

lemma slot_price (hq : (q:ℝ) ≤ exp L) :
    ((C.D*(q*C.D):ℕ):ℝ) ≤ exp (5*L) := by
  apply (denom_prod C.price (denom_prod hq C.price)).trans
  rw [exp_le_exp]
  linarith

end Pieces

end DE
end FourTerm
