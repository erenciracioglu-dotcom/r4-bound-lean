module

public import FourTermBound.DVPieceCount
public import FourTermBound.DVFinite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DN.Parts
variable {n q M : ℕ} {V : Progressions n}

namespace Plan
variable (P : Plan V q M) {x y : Fin n → ℕ}



lemma card_mean (U : Progressions n) (f : Pt n → ℝ) :
    U.support.card * avg U.support f = ∑ z ∈ U.support, f z := by
  have hh : (U.support.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr U.present).ne'
  rw [avg,mul_div_cancel₀ _ hh]

theorem sample {ε : ℝ} (he : 0 ≤ ε) (f : Pt n → ℝ) (g : (Fin n → ℕ) → Pt n → ℝ)
    (hh : ∀ z ∈ V.support, f z ≤ 2)
    (ht : ∀ x ∈ P.starts, ∀ z ∈ (P.piece x).support, f z ≤ g x z + ε) :
    V.support.card * (avg V.support f - 2*(n:ℝ)/M - ε) ≤
      ∑ x ∈ P.starts, (P.piece x).support.card * avg (P.piece x).support (g x) := by
  have h₁ : (∑ z ∈ V.support \ P.union, f z) ≤ 2*((n:ℝ)/M * V.support.card) := by
    refine (sum_le_sum (s:=V.support \ P.union) (g:=fun _ => (2:ℝ))
      (fun z hz => hh z (mem_sdiff.mp hz).1)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left P.omitted (by norm_num)
  have h₂ : (∑ z ∈ P.union, f z) ≤
      (∑ x ∈ P.starts, (P.piece x).support.card * avg (P.piece x).support (g x)) +
      V.support.card * ε := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right P.total he) _)
    rw [union,sum_biUnion P.distinct,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [card_mean]
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using sum_le_sum (ht x hx)
  have hs := sum_sdiff P.union_sub (f:=f)
  rw [mul_sub,mul_sub,card_mean,mul_div_assoc]
  linarith only [hs,h₁,h₂]

end Plan
end DN.Parts
end FourTerm
