module

public import FourTermBound.DVDRRect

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

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def uniform (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => intervalLaw

instance uniform_prob : IsProbabilityMeasure (uniform ι) := by unfold uniform; infer_instance

lemma uniform_fin (a : ℕ) : cubeLaw a = uniform (Fin a) := cube_pi a

lemma extract_law (v : ι → κ) (hv : Function.Injective v) :
    MeasurePreserving (fun x : κ → ℝ => fun i => x (v i)) (uniform κ) (uniform ι) := by
  have hm : Measurable (fun x : κ → ℝ => fun i => x (v i)) := by fun_prop
  refine ⟨hm,Eq.symm (Measure.pi_eq ?_)⟩
  intro I hI
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hI)]
  have hu : ((fun x : κ → ℝ => fun i => x (v i)) ⁻¹' Set.univ.pi I) =
      {x | ∀ j, x (v j) ∈ I j} := by
    ext x
    simp
  let W (k : κ) := if h : ∃ j, v j = k then I (Classical.choose h) else Set.univ
  have he (j : ι) : W (v j) = I j := by
    unfold W
    have h : ∃ i, v i = v j := ⟨j,rfl⟩
    rw [dite_eq_left h,hv (Classical.choose_spec h)]
  have hU (k : κ) (h : k ∉ univ.image v) : W k = Set.univ := by
    simp only [mem_image,mem_univ,true_and] at h
    simp only [W,dite_eq_right h]
  have hs : {x : κ → ℝ | ∀ j, x (v j) ∈ I j} = Set.univ.pi W := by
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
  rw [hu,hs,uniform,Measure.pi_pi]
  rw [← prod_subset (subset_univ (univ.image v)) (fun k _ hk => by rw [hU k hk]; simp),
    prod_image hv.injOn]
  simp only [he]

lemma uniform_pair :
    MeasurePreserving (fun p : (ι → ℝ) × (κ → ℝ) => Sum.elim p.1 p.2)
      ((uniform ι).prod (uniform κ)) (uniform (ι ⊕ κ)) :=
  measurePreserving_sumPiEquivProdPi_symm (X:=fun _ => ℝ) (fun _ => intervalLaw)

end DR
end FourTerm
