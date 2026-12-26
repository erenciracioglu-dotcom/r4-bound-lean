module

public import FourTermBound.DVSampleRanges

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

theorem certified (hs : Sides J N) (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b)
    (hl : b^200000 ≤ log N) (hi : I.Long (100*log N))
    (he : 64*exp (-b) ≤ ε) (he' : ε ≤ 1/100) :
    Ranges I J N (widths I N ε) b ∧ allowance (N:=N) I J (widths I N ε) ε := by
  have hp : 0 ≤ ε := (show 0 ≤ 64*exp (-b) by positivity).trans he
  have hu := fun i => upper hp hs.nonzero (I.H i)
  have hN := hs.nonzero
  refine ⟨⟨hs,hb,hn,hl,hi,?_,?_⟩,?_⟩
  · intro i
    have hh : (N:ℝ)^100 ≤ I.H i := by
      have ht : log ((N:ℝ)^100) ≤ log (I.H i) := by
        rw [log_pow,Nat.cast_ofNat]
        exact hi i
      have hpos : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
      exact (log_le_log_iff (by positivity) hpos).mp ht
    have hx := margin hN ((le_self_pow₀ (by linarith only [hb] : 1 ≤ b)
      (by decide : (200000:ℕ) ≠ 0)).trans hl) hh
    exact lower_raw he hN _ ((one_le_pow₀ (by exact_mod_cast hN : 1 ≤ (N:ℝ))).trans hx)
  · intro i
    unfold widths
    linarith only [hu i,mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) (I.H i))]
  intro i
  rw [hs.dim,Nat.cast_ofNat]
  exact hu i

def rate (n : ℕ) (c α : ℝ) := c*α/(1000*n)

lemma rate_cost (hn : 0 < n) (hc : 0 < c) (hc' : c ≤ 1)
    (ha : 0 < a) (ha' : a ≤ 1) :
    0 ≤ rate n c a ∧ rate n c a ≤ 1/100 ∧ 2*rate n c a*n ≤ c*a/4 := by
  have hu : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨by unfold rate; positivity,?_,?_⟩
  · rw [rate,div_le_iff₀ (by positivity)]
    linarith only [hu,mul_le_mul hc' ha' ha.le zero_le_one]
  rw [rate]
  field_simp
  norm_num

end DI.Sample
end FourTerm
