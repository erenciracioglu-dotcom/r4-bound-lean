module

public import FourTermBound.DVDigitStep

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

variable {b : ℕ}

theorem digit_split (hp : p.Prime) (e b : ℕ) (A B : Fin m → Pt n) :
    values p e (b+1) A B ⊆ (values p e 0 A B).biUnion fun v =>
      (values p e b (adjust A B v) (fun i => times p (B i))).image (fun z => v + times p z) := by
  intro u hu
  obtain ⟨hu,y,x,hx,ht⟩ := mem_filter.mp hu
  let v := rems p u
  have hv : v ∈ cube m p := rems_mem hp.pos _
  have h' : Matches p v u := match_rems _ _
  obtain ⟨z,hz⟩ := match_point h'.symm
  apply mem_biUnion.mpr
  refine ⟨v,mem_filter.mpr ⟨by simpa only [Nat.zero_add,pow_one] using hv,?_⟩,
    mem_image.mpr ⟨z,mem_filter.mpr ⟨?_,?_⟩,hz⟩⟩
  · refine ⟨y,x,?_,fun i => ⟨(ht i).1,?_⟩⟩
    · rw [Nat.zero_add,pow_one]
      exact h'.trans (hx.mod (dvd_pow_self _ (Nat.succ_ne_zero _)))
    · rw [pow_zero,one_mul]
      exact fun h => (ht i).2 (dvd_mul_of_dvd_right h _)
  · apply quotient_mem hv
    rw [hz,← pow_succ' p (b+1)]
    exact hu
  · exact next_digit e b hp.pos (by rw [hz]; exact hx) y ht

theorem digit_iteration (hp : p.Prime) (e : ℕ)
    (N : ℕ) (h : ∀ A B : Fin m → Pt n, (values p e 0 A B).card ≤ N)
    (b : ℕ) (A B : Fin m → Pt n) : (values p e b A B).card ≤ N^(b+1) := by
  induction b generalizing A B with
  | zero => simpa using h A B
  | succ b ih =>
    apply (card_le_card (digit_split hp _ _ _ _)).trans
    apply card_biUnion_le.trans
    apply le_trans (sum_le_sum fun v _ => card_image_le.trans (ih (adjust A B v)
      (fun i => times p (B i))))
    rw [sum_const,smul_eq_mul,pow_succ' N (b+1)]
    exact Nat.mul_le_mul_right _ (h A B)

end CY
end FourTerm
