module

public import FourTermBound.DVAxisJoin
public import FourTermBound.DVDRView

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory DL.Reindex
namespace CX

variable {n m : ℕ} {F : Vec (n+m) → ℝ}

def glue (n m : ℕ) : Vec n × Vec m ≃ᵐ Vec (n+m) := splice finSumFinEquiv

lemma glue_eq (x : Vec n) (y : Vec m) : glue n m (x,y) = Fin.append x y := by
  rw [glue,splice_apply]
  funext i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left,← finSumFinEquiv_apply_left,join_left]
  | right i => rw [Fin.append_right,← finSumFinEquiv_apply_right,join_right]

lemma glue_preimage (n m : ℕ) :
    (glue n m) ⁻¹' (Set.Icc 0 1) = (Set.Icc 0 1) ×ˢ (Set.Icc 0 1) := by
  ext ⟨x,y⟩
  simp only [Set.mem_preimage,glue_eq,Set.mem_prod,← DR.in_box]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd m i),
      fun i => by simpa only [Fin.append_right] using h (Fin.natAdd n i)⟩
  rintro ⟨h,k⟩ i
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using h i
  | right i => simpa only [Fin.append_right] using k i

lemma glue_preserves (n m : ℕ) :
    MeasurePreserving (glue n m) ((cubeLaw n).prod (cubeLaw m)) (cubeLaw (n+m)) := by
  have ht : MeasurePreserving (glue n m) volume volume := splice_preserves finSumFinEquiv
  rw [cubeLaw,cubeLaw,cubeLaw,Measure.prod_restrict,← glue_preimage]
  exact ht.restrict_preimage measurableSet_Icc

theorem split_times (hf : Integrable F (cubeLaw (n+m))) :
    (∫ z, F z ∂cubeLaw (n+m)) =
      ∫ x, ∫ y, F (Fin.append x y) ∂cubeLaw m ∂cubeLaw n := by
  have hi := ((glue_preserves n m).integrable_comp_emb (glue n m).measurableEmbedding).mpr hf
  apply ((glue_preserves n m).integral_comp' F).symm.trans
  apply (integral_prod _ hi).trans
  simp only [Function.comp_apply,glue_eq]

theorem split_times_rev (hf : Integrable F (cubeLaw (n+m))) :
    (∫ z, F z ∂cubeLaw (n+m)) =
      ∫ y, ∫ x, F (Fin.append x y) ∂cubeLaw n ∂cubeLaw m := by
  have hi := ((glue_preserves n m).integrable_comp_emb (glue n m).measurableEmbedding).mpr hf
  apply ((glue_preserves n m).integral_comp' F).symm.trans
  apply (integral_prod_symm _ hi).trans
  simp only [Function.comp_apply,glue_eq]

end CX
end FourTerm
