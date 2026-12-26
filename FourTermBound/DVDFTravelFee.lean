module

public import FourTermBound.DVDFMeanBudget
public import FourTermBound.DVDFTestAverage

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

open scoped ComplexConjugate
variable {R : Progressions m}

variable {P : Mesh.Partition I b} {A : Slopes I.n J.n} {j : Pt J.n}
variable (hb : 100 ≤ b)
include hb


lemma window_cost (hs : Settings I J N U S b) :
    (J.n:ℝ)*exp b*exp (2*b^21)*exp b/N ≤ precision b*exp (-(700*b)) := by
  have hp : 0 < (N:ℝ) := (exp_pos _).trans_le (Paths.wide_parameters hs hb)
  have ha : (J.n:ℝ) ≤ exp b := by
    rw [hs.dim,Nat.cast_ofNat]
    linarith only [hb,add_one_le_exp b]
  rw [div_le_iff₀ hp]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (exp_pos _).le) (exp_pos _).le) (exp_pos _).le).trans
  rw [precision,← exp_log hp,← exp_add,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [hb,hs.short,power_step hb (by decide : 1 < 2),
    power_step hb (by decide : 2 < 20),power_step hb (by decide : 20 < 21),
    power_step hb (by decide : 21 < 23)]

lemma motion_cost (hs : Settings I J N U S b) (hj : j ∈ (window b J.n).support)
    (hA : A ∈ choices J.n U) (i : Fin I.n) :
    |(displacement S A j i:ℝ)| ≤ precision b*((I.H i:ℝ)*exp (-(700*b))) := by
  have he (k : Fin J.n) :
      |((Dq S j k*A i k:ℤ):ℝ)| ≤ exp b*exp (2*b^21)*(exp b*I.H i/N) := by
    have ht : |(A i k:ℝ)| ≤ U i := by exact_mod_cast in_band.mp (directions.mp hA i k)
    rw [Dq,Int.cast_mul,Int.cast_mul,Int.cast_natCast,abs_mul,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) S.step)]
    exact mul_le_mul (mul_le_mul hs.step (span hb hj k) (abs_nonneg _) (exp_pos _).le)
      (ht.trans (hs.hi i)) (abs_nonneg _) (by positivity)
  change |(↑(∑ k, Dq S j k*A i k):ℝ)| ≤ _
  rw [Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun k _ => he k)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  apply le_trans _ (show (J.n:ℝ)*exp b*exp (2*b^21)*exp b/N*I.H i ≤ _ from
    (mul_le_mul_of_nonneg_right (window_cost hb hs) (Nat.cast_nonneg _)).trans_eq (by ring))
  exact le_of_eq (by ring)

lemma test_cost (h : Moduli b M) (hn : (n:ℝ) ≤ b) (hm : (m:ℝ) ≤ b) :
    (frequencies n M).card*(4*(2*precision b*m)) ≤ exp (-(10*b)) := by
  have ht : 0 ≤ precision b := (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right (h.count hb hn)
    (show 0 ≤ 4*(2*precision b*m) by positivity)).trans
  linarith only [fee hb hm,exp_pos (-(10*b))]

end DF.Translate
end FourTerm
