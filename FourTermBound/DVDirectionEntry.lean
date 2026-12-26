module

public import FourTermBound.DVAffineRoute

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

variable {U : Fin n → ℕ} {V W : Slopes n m} {x : Pt n}
  {y z : Pt m} {i : Fin n} {j : Fin m}

def vary (V : Slopes n m) (i : Fin n) (j : Fin m) (r : ℤ) : Slopes n m :=
  fun k l => if k = i ∧ l = j then r else V k l

lemma vary_mem (hv : V ∈ choices m U) {r : ℤ} (hr : r ∈ band (U i)) :
    vary V i j r ∈ choices m U := by
  rw [directions]
  intro k l
  unfold vary
  split
  · rename_i h
    rw [h.1]
    exact hr
  exact directions.mp hv _ _

lemma apart (h : y j ≠ z j)
    (hv : motion V y = motion V z) (hw : motion W y = motion W z)
    {r s : ℤ} (he : vary V i j r = vary W i j s) :
    V = W ∧ r = s := by
  have hh : ∀ k l, ¬ (k = i ∧ l = j) → V k l = W k l := by
    intro k l hkl
    simpa only [vary,ite_eq_right hkl] using congrFun (congrFun he k) l
  have ht : ∀ v : Pt m, (motion V v) i - (motion W v) i = v j * (V i j-W i j) := by
    intro v
    change (∑ l, v l * V i l) - (∑ l, v l * W i l) = _
    rw [← sum_sub_distrib,sum_eq_single j, mul_sub]
    · intro l _ hl
      rw [hh i l (fun hab => hl hab.2),sub_self]
    simp
  have hu := ht y
  rw [hv,hw,ht,← sub_eq_zero,← sub_mul] at hu
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr h.symm))
  refine ⟨?_,by simpa [vary] using congrFun (congrFun he i) j⟩
  ext k l
  by_cases hkl : k = i ∧ l = j
  · rw [hkl.1,hkl.2,he']
  exact hh k l hkl

lemma off_diagonal (i : Fin n) (h : y ≠ z) (U : Fin n → ℕ) :
    ((choices m U).filter fun V => motion V y = motion V z).card * (2*U i+1) ≤
      (choices m U).card := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [← band_size,← card_product]
  apply card_le_card_of_injOn fun p => vary p.1 i j p.2
  · intro p hp
    exact vary_mem (mem_filter.mp (mem_product.mp hp).1).1 (mem_product.mp hp).2
  intro p hp q hq he
  obtain ⟨hu,hv⟩ := apart hj (mem_filter.mp (mem_product.mp hp).1).2
    (mem_filter.mp (mem_product.mp hq).1).2 he
  exact Prod.ext hu hv

end DI.Sample
end FourTerm
