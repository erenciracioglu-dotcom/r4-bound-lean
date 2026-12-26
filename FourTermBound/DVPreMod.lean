module

public import FourTermBound.DVMeansReal
public import FourTermBound.DVModScale

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
attribute [local irreducible] B P T
namespace DT.Label
variable {p d m k : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} (M : Modular O) (Y : Label O)

def factor (f : Pt I.n → ℝ) (i : Pt I.n) :=
  if S.active i ∧ O.omitted i then
    Y.scale * ((Y.R.val (normalized I i) * cutoff (S.localArg i) *
      shape (radius (B p)) (O.real i-Y.z)) * f i)
  else 0

def full (f : Pt I.n → ℝ) (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  S.costAt (Y.factor f) i u v * Y.density M i u v

def value (f : Pt I.n → ℝ) := mean I.sites S.J S.V (Y.full M f)

lemma factor_bound (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p)
    {f : Pt I.n → ℝ} {i : Pt I.n} (hf : |f i| ≤ 1) :
    |Y.factor f i| ≤ exp (B p^82)*indicator (S.active i) := by
  have hs := Y.scale_bound hx hd
  rw [factor]
  split
  · next h =>
    have ht := cap_mul (cap_mul (Y.R.cap (normalized I i)) (cutoff_cap (S.localArg i)))
      (O.tent_cap Y.z (S.localArg i))
    rw [indicator,ite_eq_left h.1,mul_one,abs_mul,abs_of_nonneg hs.1]
    apply (mul_le_of_le_one_right hs.1 _).trans hs.2
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg ht.1).trans_le ht.2)).trans hf
  · rw [abs_zero]
    apply mul_nonneg (exp_pos _).le
    unfold indicator
    split <;> norm_num

lemma lift_eq (f : Pt I.n → ℝ) (L : DQ.Branch M.D) (hL : (L.g:ℝ) ≤ exp (B p^200))
    (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :
    S.costAt (Y.factor f) i u v * L.reweight i (O.deck i) u v (Y.evalAt M i u v) =
      (Y.term M L hL).price * (Y.term M L hL).integrand f i u v := by
  rw [Setup.costAt,factor,DQ.Branch.reweight,price,Term.integrand,term_allowed]
  by_cases h : L.agree i (O.deck i) u v
  · by_cases he : S.active i ∧ O.omitted i
    · rw [ite_eq_left he,ite_eq_left h,ite_eq_left (And.intro h he),adjusted_eq]
      simp only [term]
      rw [S.weight_mul i u v ((Y.factors M L).score O.E O.H Y.z i u v)]
      ring
    · simp only [h,true_and,he,ite_false,zero_mul,mul_zero]
  · simp only [h,false_and,ite_false,mul_zero]

end DT.Label
end FourTerm
