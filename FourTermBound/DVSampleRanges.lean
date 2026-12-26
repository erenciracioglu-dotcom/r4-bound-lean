module

public import FourTermBound.DVSampleWidth
public import FourTermBound.DVParameterSize
public import FourTermBound.DVPathYield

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

/-- Quantitative sampling conditions used for DH and the scalar comparison. -/
structure Ranges (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ) : Prop extends Sides J N where
  large : 100 ≤ b
  dim_bound : (I.n:ℝ) ≤ b
  length : b^200000 ≤ log N
  old : I.Long (100*log N)
  lower : ∀ i, exp (-b)*I.H i/N ≤ U i
  upper : ∀ i, 3200*(N:ℝ)*U i ≤ I.H i

variable (h : Ranges I J N U b)

include h
lemma large_log : b ≤ log N :=
  (le_self_pow₀ (by linarith only [h.large]) (by decide : (200000:ℕ) ≠ 0)).trans h.length

lemma large_side (i : Fin I.n) : (N:ℝ)^100 ≤ I.H i := by

  have he : log ((N:ℝ)^100) ≤ log (I.H i) := by
    rw [log_pow,Nat.cast_ofNat]
    exact h.old i
  have hp : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  exact (log_le_log_iff (by have hn := h.toSides.nonzero; positivity) hp).mp he

lemma many_choices (i : Fin I.n) : (N:ℝ)^66 ≤ U i :=
  (margin h.toSides.nonzero (large_log h) (large_side h i)).trans (h.lower i)

lemma few_collisions (i : Fin I.n) :
    (J.sites.card:ℝ)^2/(2*(U i:ℝ)+1) ≤ exp (-b) := by
  have hn := h.toSides.nonzero
  have hl : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hm : (N:ℝ)⁻¹ ≤ exp (-b) := by
    rw [exp_neg]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      ((le_log_iff_exp_le (by positivity)).mp (large_log h))
  apply le_trans _ hm
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h.toSides.count 2) (by positivity)).trans
  apply (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < (N:ℝ)^66)
    (show (N:ℝ)^66 ≤ 2*(U i:ℝ)+1 by linarith only [many_choices h i,Nat.cast_nonneg (α:=ℝ) (U i)])).trans
  rw [← pow_mul]
  field_simp
  exact pow_le_pow_right₀ hl (by decide)

lemma enough (hf : Sparse I f) (h0 : 0 < I.n) (hc : c ≤ 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1/10)
    (hs : exp (-b) ≤ c * avg I.sites f / 4)
    (hh : 2*ε*I.n ≤ c * avg I.sites f / 4)
    (hu : allowance (N:=N) I J U ε) :
    c * avg I.sites f / 2 ≤ (rule I J.n U).prob (good I J f c) :=
  productive ⟨0,h0⟩ hu h.sides hf he he' hc hh ((few_collisions h ⟨0,h0⟩).trans hs)

end DI.Sample
end FourTerm
