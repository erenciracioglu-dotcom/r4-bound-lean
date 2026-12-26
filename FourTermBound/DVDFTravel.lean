module

public import FourTermBound.DVDFBezout
public import FourTermBound.DVDFRare

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Paths
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r : ℝ}
  {L : Finset (Pt n)} {f g : Pt n → ℝ} {x y : Pt n}
  {T : Finset (Pt m)} {z w : Pt m} {V W : Slopes n m}
  {R H : Finset (Slopes n m)} {U : Fin n → ℕ}

open DG
variable {S : Progressions J.n} {A : Axes J.n} {U₀ : Fin I.n → ℕ}


lemma level_coeff (hb : 100 ≤ b) :
    (level (100*b):ℝ)*2*exp (-(500*b)) ≤ exp (-(100*b))*exp (-b) := by
  have hq : 100 ≤ 100*b := by linarith only [hb]
  have hh : 2 ≤ exp b := by linarith only [hb,add_one_le_exp b]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (level_upper hq) hh
    (by norm_num) (exp_pos _).le) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [hb]

lemma travel_long (h : Settings I J N U₀ S b) (hb : 100 ≤ b) (i : Fin I.n) :
    (N:ℝ)^2 ≤ exp (-(500*b))*I.H i := by
  have hp : 0 < (N:ℝ) := (exp_pos _).trans_le (wide_parameters h hb)
  have ht : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),← log_le_log_iff (by positivity) ht,
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,Nat.cast_ofNat]
  have hi : 500*b ≤ b^23 := by
    have he := pow_le_pow_right₀ (show 1 ≤ b by linarith only [hb]) (by decide : (3:ℕ) ≤ 23)
    have hh : 500 ≤ b^2 := by nlinarith only [hb]
    linarith only [he,mul_le_mul_of_nonneg_right hh (show 0 ≤ b by linarith only [hb])]
  linarith only [hi,h.short,h.long i]

lemma travel_bounds (h : Settings I J N U₀ S b) (hb : 100 ≤ b) (i : Fin I.n) {x : ℤ}
    (hx : |(x:ℝ)| ≤ exp (-(500*b))*I.H i) :
    (level (100*b):ℝ)*(|(x:ℝ)|+(N:ℝ)^2) ≤ exp (-(100*b))*U₀ i*N ∧
    (N:ℝ) ≤ exp (-(100*b))*U₀ i := by
  have hp : 0 < (N:ℝ) := (exp_pos _).trans_le (wide_parameters h hb)
  have hl := (div_le_iff₀ hp).mp (h.lo i)
  have he := travel_long h hb i
  have ht := mul_le_mul_of_nonneg_left hl (exp_pos (-(100*b))).le
  rw [← mul_assoc,← mul_assoc] at ht
  constructor
  · apply le_trans _ ht
    apply le_trans _ (mul_le_mul_of_nonneg_right (level_coeff hb)
      (Nat.cast_nonneg (α:=ℝ) (I.H i)))
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hx,he]) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  rw [← sq]
  apply he.trans
  apply le_trans _ ht
  exact mul_le_mul_of_nonneg_right (by rw [← exp_add,exp_le_exp]; linarith only [hb])
    (Nat.cast_nonneg _)

end DF.Paths
end FourTerm
