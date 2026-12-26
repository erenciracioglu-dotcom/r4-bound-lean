module

public import FourTermBound.DVPivotPack
public import FourTermBound.DVAngleSum

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open Pack
variable {I : Box} {f g' : Pt I.n → ℝ} {v : Vec I.n} {r ε : ℝ}

def twice (I : Box) (x : Pt I.n) := ∀ j, |(x j:ℝ)| ≤ 2*I.H j

def linearError (v : Vec n) (f : Pt n → ℝ) (i : Fin n) := residual (v i - Pack.slope f i)

def tag (I : Box) (v : Vec I.n) (r : ℝ) (f : Pt I.n → ℝ) : Vec (I.n+1) :=
  Fin.cons (Int.fract (f 0)) fun i => (((I.H i:ℝ)*linearError v f i)/exp (10*r)+2)/4

lemma tag_unit (h : load I (v-Pack.slope f) ≤ exp (10*r)) (i : Fin (I.n+1)) :
    FourTerm.Dyadic.Unit (tag I v r f i) := by
  cases i using Fin.cases with
  | zero =>
    rw [tag,Fin.cons_zero]
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  | succ j =>
    rw [tag,Fin.cons_succ]
    have he : |(I.H j:ℝ)*linearError v f j/exp (10*r)| ≤ 1 := by
      rw [abs_div,abs_of_pos (exp_pos _),abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
        div_le_iff₀ (exp_pos _),one_mul]
      exact (Pack.dist _ _).trans ((amp_coord I (v-Pack.slope f) j).trans h)
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

lemma tag_slope (h : Bounded (tag I v r f - tag I v r g') ε)
    (i : Fin I.n) : I.H i * |linearError v f i - linearError v g' i| ≤ 4*ε*exp (10*r) := by
  have hh := h i.succ
  rw [Pi.sub_apply,tag,tag,Fin.cons_succ,Fin.cons_succ] at hh
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (I.H i)),← abs_mul,
    ← div_le_iff₀ (exp_pos _),← abs_of_pos (exp_pos _),← abs_div,abs_le]
  rw [mul_sub,sub_div]
  rw [abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

lemma error_sum (x : Pt I.n) (hx : twice I x)
    (h : Bounded (tag I v r f - tag I v r g') ε) :
    |∑ i, (linearError v f i - linearError v g' i)*x i| ≤ I.n*(8*ε*exp (10*r)) := by
  apply sum_bound
  intro i
  rw [abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _))
  linarith only [tag_slope h i]

lemma tag_difference (hf : Affine f) (hg : Affine g') (x : Pt I.n) (hx : twice I x)
    (h : Bounded (tag I v r f - tag I v r g') ε) :
    |residual (f x-g' x)| ≤ ε + I.n*(8*ε*exp (10*r)) := by
  let p (F : Pt I.n → ℝ) : ℤ :=
    ⌊F 0⌋ - ∑ i, nearest (v i-Pack.slope F i)*x i
  have he (F : Pt I.n → ℝ) (hF : Affine F) :
      F x - p F = Int.fract (F 0) +
        ∑ i, (v i - linearError v F i)*x i := by
    have hm (i) : v i - linearError v F i =
        Pack.slope F i + nearest (v i-Pack.slope F i) := by
      unfold linearError residual
      ring
    simp only [hm,add_mul,sum_add_distrib,p,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.fract]
    rw [slope_form hF x,form]
    ring
  have h₀ := h 0
  rw [Pi.sub_apply,tag,tag,Fin.cons_zero,Fin.cons_zero] at h₀
  apply (residual_le _ (p f-p g')).trans
  rw [Int.cast_sub,sub_sub_sub_comm,he f hf,he g' hg,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply add_le_add h₀
  rw [abs_sub_comm,← sum_sub_distrib]
  simp_rw [← sub_mul,sub_sub_sub_cancel_left]
  exact error_sum x hx h

end DJ
end FourTerm
