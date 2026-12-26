module

public import FourTermBound.DVDEShift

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

variable {z w : Pt I.n}

structure Step (I : Box) (D Q : ℕ) (L : ℝ) (x : Vec I.n) : Prop where
  pos : 0 < Q
  multiple : D ∣ Q
  more : NearGrid I Q (exp (2*L)) x
  fresh : ¬ NearGrid I D (exp (4*L)) x

lemma Siblings.step_of_gap (h : Siblings V W D)
    (hv : DI.Slice L I V) (hw : DI.Slice L I W)
    (hl : 10 ≤ L) (hn : (I.n:ℝ) ≤ L) (hi : I.Long (12*L))
    (hh : 2*exp (-L) ≤ ‖phase V c x - phase W c x‖) :
    Step I D V.step L x := by
  refine ⟨V.positive,h.dvd,?_,?_⟩
  · by_cases he : exp (-L) ≤ ‖phase V c x‖
    · exact large_mean hv he
    rw [h.step]
    apply large_mean (c:=c) hw
    change exp (-L) ≤ ‖phase W c x‖
    linarith only [he,hh,norm_sub_le (phase V c x) (phase W c x)]
  intro hx
  have hm (i : Fin I.n) : (V.step:ℝ) ≤ exp (-(10*L)) * I.H i := by
    apply hv.step.trans
    have hp : (0:ℝ) < I.H i := by exact_mod_cast I.pos i
    have hh' : exp (12*L) ≤ I.H i := (le_log_iff_exp_le hp).mp (hi i)
    apply le_trans _ (mul_le_mul_of_nonneg_left hh' (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [hl]
  have ht := hh.trans (h.bound hx hm)
  have hu : (I.n:ℝ) ≤ exp L := by linarith only [hn,add_one_le_exp L]
  rw [← exp_add,← mul_assoc] at ht
  have hc := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 8)) (exp_pos _).le)
  rw [mul_assoc,← exp_add] at hc
  have hs : 8 * exp (L+(4*L + -(10*L))) < 2 * exp (-L) := by
    have hr : 8 < 2 * exp (4*L) := by linarith only [hl,add_one_le_exp (4*L)]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hr (exp_pos _))
    rw [mul_assoc,← exp_add]
    exact le_of_eq (by ring_nf)
  exact hs.not_ge hc

end DE
end FourTerm
