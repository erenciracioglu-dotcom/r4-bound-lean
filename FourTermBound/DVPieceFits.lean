module

public import FourTermBound.DVPieceCount

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DN.Parts
variable {I : Box} {q M : ℕ} {V : Progressions I.n} {a b : ℝ}
namespace Plan
variable (P : Plan V q M) {x y : Fin I.n → ℕ}

include P in
lemma cost (hc : exp a * (M:ℝ)^4 ≤ exp b) : exp a * (q:ℝ) ≤ exp b := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos a).le) hc
  exact (Nat.cast_le.mpr P.upper).trans (le_self_pow₀ (by exact_mod_cast
    (show 1 ≤ M by linarith only [P.large])) (by decide))

lemma fits (hx : x ∈ P.starts) (hv : DI.Slice a I V) (hc : exp a * (M:ℝ)^4 ≤ exp b) :
    DI.Slice b I (P.piece x) := by
  refine ⟨Subset.trans (P.inside hx) hv.subset,?_,?_⟩
  · simp only [piece,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hv.step (Nat.cast_nonneg q)).trans (P.cost hc)
  intro i
  have ht := hv.length i
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at ht ⊢
  refine ht.trans ?_
  have he : (V.len i:ℝ) ≤ (M:ℝ)^4 * (P.piece x).len i := by
    exact_mod_cast (P.group i).length
  calc
    _ ≤ (M:ℝ)^4 * (P.piece x).len i * exp a :=
      mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ = (P.piece x).len i * (exp a * (M:ℝ)^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

lemma scale (hv : DI.Slice a I V) (hc : exp a * (M:ℝ)^4 ≤ exp b)
    (i : Fin I.n) (hh : exp b ≤ I.H i) : M^4 ≤ V.len i := by
  have ht := hv.length i
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at ht
  have he := le_of_mul_le_mul_left ((hc.trans hh).trans (ht.trans_eq (mul_comm _ _))) (exp_pos a)
  exact_mod_cast he

end Plan
end DN.Parts
end FourTerm
