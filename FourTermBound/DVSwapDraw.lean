module

public import FourTermBound.DVJointRule

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Rule
open Function
variable {ι σ : Type} [DecidableEq ι] (i : ι)

def exchange (i : ι) (v : (ι → σ) × σ) := (update v.1 i v.2, v.1 i)

lemma exchange_twice (v : (ι → σ) × σ) : exchange i (exchange i v) = v := by
  simp [exchange,update_idem,update_eq_self]

variable [Fintype ι] (pool : ι → Finset σ) (w : ι → σ → ℝ)

lemma exchange_mem (v : (ι → σ) × σ) (hv : v ∈ Fintype.piFinset pool ×ˢ pool i) :
    exchange i v ∈ Fintype.piFinset pool ×ˢ pool i := by
  simp only [exchange,mem_product,Fintype.mem_piFinset] at hv ⊢
  refine ⟨fun j => ?_,hv.1 i⟩
  by_cases hj : j = i
  · subst j
    simpa using hv.2
  simpa [hj] using hv.1 j

lemma exchange_weight (z : ι → σ) (x : σ) :
    (∏ j, w j (z j)) * w i x = (∏ j, w j (update z i x j)) * w i (z i) := by
  have he : ∏ j ∈ univ.erase i, w j (z j) = ∏ j ∈ univ.erase i, w j (update z i x j) := by
    exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  rw [← prod_erase_mul _ _ (mem_univ i),he,← prod_erase_mul univ
    (fun j => w j (update z i x j)) (mem_univ i),update_self,mul_right_comm]

theorem replace_draw (ht : ∑ x ∈ pool i, w i x = 1) (g : (ι → σ) → ℝ) :
    ∑ z ∈ Fintype.piFinset pool, (∏ j, w j (z j)) * g z =
    ∑ z ∈ Fintype.piFinset pool, (∏ j, w j (z j)) *
      ∑ x ∈ pool i, w i x * g (update z i x) := by
  let S := Fintype.piFinset pool ×ˢ pool i
  let f (v : (ι → σ) × σ) := (∏ j, w j (v.1 j)) * w i v.2 * g v.1
  have he : ∑ v ∈ S, f v = ∑ v ∈ S, f (exchange i v) :=
    (sum_nbij' (exchange i) (exchange i) (exchange_mem i pool) (exchange_mem i pool)
      (fun v _ => exchange_twice i v) (fun v _ => exchange_twice i v) (fun _ _ => rfl) :
        ∑ v ∈ S, f (exchange i v) = ∑ v ∈ S, f v).symm
  have hw (z : ι → σ) (x : σ) :
      f (exchange i (z,x)) = (∏ j, w j (z j)) * (w i x * g (update z i x)) := by
    rw [← mul_assoc,exchange_weight i w]
    rfl
  rw [sum_product,sum_product] at he
  simp only [hw,← mul_sum] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun z _ => ?_
  simp only [f,← sum_mul,← mul_sum,ht,mul_one]

end Rule
end FourTerm
