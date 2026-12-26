module

public import FourTermBound.DVDFReproduce

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ Ω : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α]
  {μ : β → Measure α} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}
  {v : κ → β} {H : (κ → β) → Prop}

variable [Fintype β] [DecidableEq β]

omit [Fintype β] [DecidableEq β] in
lemma array_square (h : ∀ i, Full (μ i)) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (H : (κ → β) → Prop) (v : κ → β) (z : κ → α) :
    total (μ ∘ v) univ (fun w => array μ ν X a H (join v w) ^ 2) z =
      mass ν (fun x => a x * entry (array μ ν X a H) v (X x)) := by
  by_cases hv : H v
  · simp only [entry,array_read,ite_eq_left hv,square_coeff h]
  simp only [entry,array_read,ite_eq_right hv,zero_pow (by decide : (2:ℕ) ≠ 0),zero_total,
    mul_zero,mass,sum_const_zero]

/-- Each allowed tuple contributes exactly its squared norm even when
different orders of the same label set are included. -/
theorem duality (h : ∀ i, Full (μ i)) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (H : (κ → β) → Prop) (z : κ → β × α) :
    sectionSum μ (array μ ν X a H) univ z =
      mass ν (fun x => a x * polynomial (array μ ν X a H) (X x)) := by
  rw [sectionSum,unbundle μ _ z (fun _ => Prod.snd ∘ z)]
  simp only [polynomial,mul_sum,array_square h,mass_sum]

omit [Fintype β] in
lemma feature_center (h : ∀ i, Full (μ i)) (hv : Injective v)
    (i : κ) (u z : β → α) :
    one μ (v i) (fun w => feature μ v u (w ∘ v)) z = 0 := by
  let P := ∏ j ∈ univ.erase i, kernel (μ (v j)) (u (v j)) (z (v j))
  have he b : feature μ v u (update z (v i) b ∘ v) =
      kernel (μ (v i)) (u (v i)) b * P := by
    rw [feature,← mul_prod_erase _ _ (mem_univ i)]
    simp only [comp_apply,update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (hv.ne (mem_erase.mp hj).1)]
  simp only [one,he,← mul_assoc,← sum_mul]
  exact mul_eq_zero_of_left ((h (v i)).center _) _

omit [Fintype β] in
lemma coeff_center (h : ∀ i, Full (μ i)) (hv : Injective v)
    (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ) (i : κ) (z : β → α) :
    one μ (v i) (fun w => coeff μ ν X a v (w ∘ v)) z = 0 := by
  have he := total_mass μ {v i} ν (fun x w => a x*feature μ v (X x) (w ∘ v)) z
  have ht (x) := scale μ {v i} (a x) (fun w => feature μ v (X x) (w ∘ v)) z
  simp_rw [ht] at he
  simp only [show ({v i} : Finset β) = insert (v i) ∅ from rfl,outer μ (notMem_empty _),
    empty,feature_center h hv,mul_zero] at he
  exact he.trans (by simp [mass])

omit [Fintype β] in
lemma centered (h : ∀ i, Full (μ i)) (hH : ∀ v, H v → Injective v)
    (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ) : Centered μ (array μ ν X a H) := by
  constructor
  · intro v hv z
    rw [entry,array_read,ite_eq_right (fun hh => hv (hH v hh))]
  intro v i z
  by_cases he : H v
  · have hh : entry (array μ ν X a H) v = fun w => coeff μ ν X a v (w ∘ v) := by
      ext w
      rw [entry,array_read,ite_eq_left he]
    rw [hh,coeff_center h (hH _ he)]
  simp [entry,array_read,he,one]

end DF.Tensor
end FourTerm
