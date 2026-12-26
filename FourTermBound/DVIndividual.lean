module

public import FourTermBound.DVCommonTests

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI
variable {I : Box} {C D n : ℕ} {t c b R : ℝ} {f : Pt I.n → ℝ}

/-- A separate choice of group and test for each f before passing to a
common list. The excess in the exponent in size pays for the list. -/
def separate (C n : ℕ) (t : ℝ) := (C:ℝ)*(2+n+complexity t)^(10^10:ℕ)

def Individual (C : ℕ) (c : ℝ) : Prop :=
  ∀ (I : Box) (t : ℝ), 0 < I.n → 0 < t → t ≤ 1 →
    let R := separate C I.n t
    I.Long (R^8) →
    ∀ f : Pt I.n → ℝ, Sparse I f → t/2 ≤ avg I.sites f →
      ∃ A : Item, A.allowed C R t ∧ ∃ V : Progressions I.n, Slice R I V ∧
        A.hit V (fun z => f z-(1+2*c)*avg I.sites f) (exp (-R))

lemma separate_large (hC : 100000 ≤ C) (n : ℕ) (t : ℝ) :
    100 ≤ separate C n t := by
  have hh : 1 ≤ 2+(n:ℝ)+complexity t := by linarith only [complexity_lower t,Nat.cast_nonneg (α:=ℝ) n]
  exact (show 100 ≤ (C:ℝ) by exact_mod_cast (show 100 ≤ C by omega)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hh))

lemma separate_fit (C n : ℕ) (t : ℝ) :
    separate C n t ^ 8 ≤ size (C^8) n t := by
  rw [separate,size,mul_pow,← pow_mul,Nat.cast_pow]
  have hh : 1 ≤ 2+(n:ℝ)+complexity t := by linarith only [complexity_lower t,Nat.cast_nonneg (α:=ℝ) n]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by decide)) (by positivity)

lemma sep_score (hR : 100 ≤ R) (hb : R^8 ≤ b) : R^5 ≤ b/100 := by
  have hp : 1 ≤ R := by linarith only [hR]
  have hn := mul_le_mul_of_nonneg_right hR (pow_nonneg (zero_le_one.trans hp) 5)
  linarith only [hn,pow_le_pow_right₀ hp (by decide : (6:ℕ) ≤ 8),hb]

lemma sep_bound (hc : 0 < c) (hc' : c ≤ 1/4) (hf : Sparse I f) {x : Pt I.n}
    (hx : x ∈ I.sites) : |f x - (1+2*c)*avg I.sites f| ≤ 2 := by
  have hl : 0 ≤ avg I.sites f := avg.nonneg fun i hi => (hf.bounds i hi).1
  have hu : avg I.sites f ≤ 1 := avg.bound ⟨_,I.origin⟩ fun i hi => (hf.bounds i hi).2
  have he := mul_le_mul (show 1+2*c ≤ 2 by linarith only [hc']) hu hl (by norm_num)
  rw [abs_le]
  constructor
  · linarith only [he,(hf.bounds _ hx).1]
  · linarith only [(hf.bounds _ hx).2,show 0 ≤ (1+2*c)*avg I.sites f by positivity]

end DI
end FourTerm
