module

public import FourTermBound.DVRandomLaw
public import FourTermBound.DVRandomCollapse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DQ
namespace Random

variable {q n l a r m : ℕ}

variable [Fact q.Prime]

lemma card_vec (q n : ℕ) [NeZero q] :
    (Fintype.card (Vec q n):ℝ) = (q:ℝ)^n := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow]

lemma union_nonzero {α : Type} (Q : Rule α) (R : Vec q n → α → Prop) {x : ℝ}
    (hx : 0 ≤ x) (h : ∀ b ≠ 0, Q.prob (R b) ≤ x) :
    Q.prob (fun i => ∃ b ≠ 0, R b i) ≤ (q:ℝ)^n*x := by
  let S := univ.erase (0 : Vec q n)
  apply (Rule.union_bound (s:=S) R (by
    rintro i _ ⟨b,hb,he⟩
    exact ⟨b,mem_erase.mpr ⟨hb,mem_univ _⟩,he⟩)).trans
  refine (sum_le_sum (fun b hb => h b (mem_erase.mp hb).1)).trans ?_
  rw [sum_const,nsmul_eq_mul,← card_vec]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hx

theorem linear_failure :
    (Rule.flat (Table q n l)).prob deficient ≤ (q:ℝ)^n/(q:ℝ)^l := by
  rw [div_eq_mul_one_div]
  apply union_nonzero _ (fun u X => collapse X u = 0) (by positivity)
  intro u hu
  rw [Rule.flat_onto (T:=fun X : Table q n l => collapse X u)
    (collapse_add u) (collapse_onto hu) (fun x => x = 0),Rule.flat_point,card_vec]

def weak (Y : Cube q a n l) : Prop :=
  ∃ b : Vec q a, b ≠ 0 ∧ deficient (combination Y b)

theorem mixed_failure :
    (Rule.flat (Cube q a n l)).prob weak ≤ (q:ℝ)^(a+n)/(q:ℝ)^l := by
  rw [pow_add,mul_div_assoc]
  apply union_nonzero _ (fun b Y => deficient (combination Y b)) (by positivity)
  intro b hb
  rw [Rule.flat_onto (T:=fun Y : Cube q a n l => combination Y b)
    (combination_add b) (combination_onto hb) deficient]
  exact linear_failure

end Random
end DQ
end FourTerm
