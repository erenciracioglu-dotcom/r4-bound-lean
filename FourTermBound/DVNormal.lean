module

public import FourTermBound.DVTent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace Smoothing

def massFactor {d : ℕ} (S : Vec d) := ∏ i, S i
def cost {d : ℕ} (S : Vec d) (r : ℝ) (q : ℕ) := massFactor S / normal S r q
variable {d : ℕ} {S : Vec d} {r : ℝ} {q : ℕ}

theorem normal_eq (S : Vec d) (r : ℝ) (q : ℕ) :
    normal S r q = ∏ i, ∑ j ∈ shifts (S i) r q, tent r (j/S i) :=
  (prod_univ_sum (fun i => shifts (S i) r q)
    (fun i (j : ℤ) => tent r (j/S i))).symm

theorem normal_lower (hs : ∀ i, 0 < S i) (hr : 0 < r) (hq : 0 < q) :
    massFactor S * (r/(4*q))^d ≤ normal S r q := by
  rw [normal_eq]
  have e := prod_mono univ (fun i => S i * (r/(4*q))) _
    (fun i => mul_nonneg (hs i).le (by positivity)) (fun i => single_lower (hs i) hr hq)
  simpa only [massFactor,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using e

lemma factor_pos (hs : ∀ i, 0 < S i) : 0 < massFactor S := prod_pos fun i _ => hs i

theorem normal_pos (hs : ∀ i, 0 < S i) (hr : 0 < r) (hq : 0 < q) :
    0 < normal S r q :=
  (mul_pos (factor_pos hs) (by positivity)).trans_le (normal_lower hs hr hq)

theorem cost_pos (hs : ∀ i, 0 < S i) (hr : 0 < r) (hq : 0 < q) :
    0 < cost S r q := div_pos (factor_pos hs) (normal_pos hs hr hq)

theorem cost_bound (hs : ∀ i, 0 < S i) (hr : 0 < r) (hq : 0 < q) :
    cost S r q ≤ (4*q/r)^d := by
  rw [cost,div_le_iff₀ (normal_pos hs hr hq)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (normal_lower hs hr hq) (by positivity))
  rw [mul_left_comm,← mul_pow,div_mul_div_cancel₀ (by positivity),div_self (by positivity),
    one_pow,mul_one]

theorem mask_region (hs : ∀ i, 0 < S i) (hr : 0 < r) {x z : Pt d}
    (hm : mask S r (x-z) ≠ 0) : x-z ∈ boxShifts S r q ↔ Matches q x z := by
  simp only [boxShifts,Fintype.mem_piFinset,mem_shifts]
  exact ⟨fun h i => (h i).2,fun h i => ⟨mask_support hs hr hm i,h i⟩⟩

end Smoothing
end FourTerm
