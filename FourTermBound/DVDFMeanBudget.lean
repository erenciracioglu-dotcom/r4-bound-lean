module

public import FourTermBound.DVDFLinearity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Translate
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r L : ℝ}
  {E F : Pt n → ℝ} {x y : Pt n} {T : Progressions m} {z w : Pt m}
  {V W : Slopes n m} {C : Progressions n} {U : Fin I.n → ℕ}
  {S : Progressions J.n} {M : Finset ℕ} {f g : Pt I.n → ℝ}

open DF.Fourier
variable {B : Finset (Pt n)} {Λ : Finset (Pt n → ℂ)} {χ : Pt n → ℂ}

variable {R : Progressions m}

def precision (b : ℝ) := exp (-(10*b^20))

def window (b : ℝ) (m : ℕ) : Progressions m :=
  ⟨1,Nat.one_pos,0,fun _ => DG.level (b^21),fun _ => DG.level_pos _⟩

variable (hb : 100 ≤ b)
include hb


lemma small : precision b ≤ 1/10 := by
  rw [precision,exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by
    linarith only [hb,large hb (by decide : 0 < 20),add_one_le_exp (10*b^20)])

lemma full (i : Fin m) : exp (b^18) ≤ precision b*(window b m).len i := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil (exp (b^21)))
    (show 0 ≤ precision b from (exp_pos _).le))
  rw [precision,← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 18 < 20),power_step hb (by decide : 20 < 21),
    large hb (by decide : 0 < 18),hb]

lemma span (hz : z ∈ (window b m).support) (i : Fin m) :
    |(z i:ℝ)| ≤ exp (2*b^21) := by
  obtain ⟨v,hv,he⟩ := mem_image.mp (((window b m).mem_support _).mp hz i)
  have ht := mem_Ico.mp hv
  simp only [window,Pi.zero_apply,Nat.cast_one,one_mul,zero_add] at he ht
  have hh := abs_of_nonneg ht.1
  apply le_trans _ (DG.level_upper (hb.trans (large hb (by decide : 0 < 21))))
  rw [← he]
  exact_mod_cast (show |v| ≤ (DG.level (b^21):ℤ) by rw [hh]; exact ht.2.le)

lemma sampling_room (hs : Settings I J N U S b) :
    exp (2*b^21) ≤ precision b * ((N:ℝ)*exp (-b)) := by
  have hp : 0 < (N:ℝ) := (exp_pos _).trans_le (Paths.wide_parameters hs hb)
  rw [precision,← exp_log hp]
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [hb,hs.short,power_step hb (by decide : 1 < 20),
    power_step hb (by decide : 20 < 21),power_step hb (by decide : 21 < 23)]

lemma window_fits (hs : Settings I J N U S b)
    {z : Pt J.n} (hz : z ∈ (window b J.n).support) (i : Fin J.n) :
    |(z i:ℝ)| ≤ precision b*S.len i :=
  (span hb hz i).trans ((sampling_room hb hs).trans
    (mul_le_mul_of_nonneg_left (hs.length i) (exp_pos _).le))

lemma fee (hn : (n:ℝ) ≤ b) :
    4*precision b*n*(exp (b^20)*4) ≤ exp (-(10*b)) := by
  have ha : 16*(n:ℝ) ≤ exp (b^20) := by
    linarith only [hn,add_one_le_exp (b^20),power_step hb (by decide : 1 < 20),hb]
  apply le_trans _ (show exp (b^20)*precision b*exp (b^20) ≤ exp (-(10*b)) from by
    rw [precision,← exp_add,← exp_add,exp_le_exp]
    linarith only [power_step hb (by decide : 1 < 20),hb])
  linarith only [mul_le_mul_of_nonneg_right ha
    (show 0 ≤ precision b*exp (b^20) by unfold precision; positivity)]

end DF.Translate
end FourTerm
