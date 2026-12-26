module

public import FourTermBound.DVDEStretch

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

variable {A : Pt m →+ Vec I.n} {p : Pt m}

def LongPart (I : Box) (V : Progressions I.n) : Prop :=
  ∀ i, (I.H i:ℝ) ≤ 2*V.step*(V.len i:ℝ)

lemma full_precision (hv : LongPart I V) (hl : 10 ≤ L)
    (hh : exp (-L) ≤ ‖phase V c x‖) : NearGrid I V.step (exp (2*L)) x := by
  intro i
  refine ⟨nearest (V.step*x i),?_⟩
  have h₀ : (V.step:ℝ) > 0 := by exact_mod_cast V.positive
  have hp : (V.len i:ℝ) > 0 := by exact_mod_cast V.nonempty i
  have he : x i - (nearest (V.step*x i):ℝ)/V.step =
      residual (V.step*x i)/(V.step:ℝ) := by
    rw [residual,sub_div,mul_div_cancel_left₀ _ h₀.ne']
  rw [he,abs_div,abs_of_pos h₀]
  apply (mul_le_mul_of_nonneg_left (hv i) (by positivity)).trans
  have hj := (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans
    (Phase.small_residual V c x i)
  have hh' := (le_div_iff₀ hp).mp hj
  rw [show |residual (V.step*x i)| / (V.step:ℝ) * (2*V.step*V.len i) =
    2*(|residual (V.step*x i)| * V.len i) by field_simp]
  have hz : |residual (V.step*x i)| * V.len i ≤ exp L := by
    rw [exp_neg,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (exp_pos L),one_mul] at hh'
    exact hh'
  rw [two_mul L,exp_add]
  exact mul_le_mul (by linarith only [hl,add_one_le_exp L]) hz (by positivity) (exp_pos _).le

lemma Siblings.separate (h : Siblings V W D)
    (hv : LongPart I V) (hw : LongPart I W)
    (hl : 10 ≤ L) (hn : (I.n:ℝ) ≤ L) (hm : ∀ i, (V.step:ℝ) ≤ exp (-(10*L))*I.H i)
    (hh : 2*exp (-L) ≤ ‖phase V c x - phase W c x‖) :
    Step I D V.step L x := by
  refine ⟨V.positive,h.dvd,?_,?_⟩
  · by_cases he : exp (-L) ≤ ‖phase V c x‖
    · exact full_precision hv hl he
    rw [h.step]
    apply full_precision (c:=c) hw hl
    linarith only [he,hh,norm_sub_le (phase V c x) (phase W c x)]
  intro hx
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
