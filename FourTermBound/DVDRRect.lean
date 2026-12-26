module

public import FourTermBound.DVDRWindow

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open scoped ENNReal
variable {ι : Type} [Fintype ι]

lemma interval_mass (x : ℝ) (hr : 0 ≤ r) :
    intervalLaw.real (Set.Icc (x-r) (x+r)) ≤ 2*r := by
  rw [measureReal_def,intervalLaw,Measure.restrict_apply measurableSet_Icc]
  apply (measureReal_mono Set.inter_subset_left isCompact_Icc.measure_lt_top.ne).trans
  rw [Real.volume_real_Icc]
  exact max_le (by linarith only) (by positivity)

lemma rect_mass (v : ι → Fin m) (hv : Function.Injective v)
    (I : ι → Set ℝ) :
    (cubeLaw m).real {x | ∀ j, x (v j) ∈ I j} = ∏ j, intervalLaw.real (I j) := by
  let W (k : Fin m) := if h : ∃ j, v j = k then I (Classical.choose h) else Set.univ
  have he (j : ι) : W (v j) = I j := by
    unfold W
    have h : ∃ i, v i = v j := ⟨j,rfl⟩
    rw [dite_eq_left h,hv (Classical.choose_spec h)]
  have hU (k : Fin m) (h : k ∉ univ.image v) : W k = Set.univ := by
    simp only [mem_image,mem_univ,true_and] at h
    simp only [W,dite_eq_right h]
  have hs : {x : Vec m | ∀ j, x (v j) ∈ I j} = Set.univ.pi W := by
    ext x
    change (∀ j, x (v j) ∈ I j) ↔ ∀ k ∈ Set.univ, x k ∈ W k
    constructor
    · intro h k _
      by_cases hk : k ∈ univ.image v
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hk
        rw [he]
        exact h j
      rw [hU _ hk]
      exact Set.mem_univ _
    intro h j
    rw [← he j]
    exact h _ (Set.mem_univ _)
  rw [hs,measureReal_def,cube_pi,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ k, intervalLaw.real (W k)) = _
  rw [← prod_subset (subset_univ (univ.image v)) (fun k _ hk => by rw [hU k hk]; simp),
    prod_image hv.injOn]
  simp only [he]

lemma rect_small (v : ι → Fin m) (hv : Function.Injective v)
    (z : ι → ℝ) (hr : 0 ≤ r) :
    (cubeLaw m).real {x | ∀ j, x (v j) ∈ Set.Icc (z j - r) (z j+r)} ≤ (2*r)^Fintype.card ι := by
  rw [rect_mass v hv (fun j => Set.Icc (z j - r) (z j+r))]
  apply (Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
    (fun j _ => interval_mass (z j) hr)).trans
  simp

end DR
end FourTerm
