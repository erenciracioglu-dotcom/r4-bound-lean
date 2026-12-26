module

public import FourTermBound.DVSplitVolume
public import FourTermBound.DVCubeAvg
public import FourTermBound.DVDeckTiles

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL.Reindex
open Matrix MeasureTheory FiberSum FiberSum.Cover Grid Smoothing
open scoped ENNReal

variable {γ β : Type} {a q : ℕ} {ι : Type} (e : γ ⊕ β ≃ Fin a)

def join (x : γ → ι) (y : β → ι) : Fin a → ι := Sum.elim x y ∘ e.symm

@[simp] lemma join_left (x : γ → ι) (y : β → ι) (i : γ) :
    join e x y (e (.inl i)) = x i := by simp [join]

@[simp] lemma join_right (x : γ → ι) (y : β → ι) (i : β) :
    join e x y (e (.inr i)) = y i := by simp [join]

lemma separate (z : Fin a → ι) :
    join e (fun i => z (e (.inl i))) (fun i => z (e (.inr i))) = z := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp

lemma join_match {x x' : Pt a} (h : Matches q x x') (y : β → ℤ) :
    Matches q (join e (fun i => x (e (.inl i))) y)
      (join e (fun i => x' (e (.inl i))) y) := by
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl i => simpa only [join_left] using h (e (.inl i))
  | inr i => simp

variable [Fintype γ] [Fintype β]

def splice : (γ → ℝ) × (β → ℝ) ≃ᵐ Vec a :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : γ ⊕ β => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)

omit [Fintype γ] [Fintype β] in
lemma splice_apply (x : γ → ℝ) (y : β → ℝ) : splice e (x,y) = join e x y := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : γ ⊕ β => ℝ)).symm (x,y)) (e j) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j
  · rw [join_left]; rfl
  · rw [join_right]; rfl

lemma splice_preserves : MeasurePreserving (splice e) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : γ ⊕ β => ℝ))

omit [Fintype γ] [Fintype β] in
lemma join_meas (y : β → ℝ) : Measurable fun x => join e x y := by
  simp only [← splice_apply]
  exact (splice e).measurable.comp (measurable_id.prodMk measurable_const)

lemma join_integral {F : Vec a → ℝ} (hf : Integrable F) :
    (∫ z, F z) = ∫ y, ∫ x, F (join e x y) := by
  have hi := ((splice_preserves e).integrable_comp_emb (splice e).measurableEmbedding).mpr hf
  apply ((splice_preserves e).integral_comp' F).symm.trans
  apply (integral_prod_symm _ hi).trans
  simp only [Function.comp_apply,splice_apply]

lemma join_lintegral {F : Vec a → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F z) = ∫⁻ y, ∫⁻ x, F (join e x y) := by
  apply ((splice_preserves e).lintegral_comp' hf.aemeasurable).symm.trans
  have hm : Measurable (F ∘ splice e) := hf.comp (splice e).measurable
  apply (lintegral_prod_symm (μ:=volume) (ν:=volume) _ hm.aemeasurable).trans
  simp only [Function.comp_apply,splice_apply]

end DL.Reindex
end FourTerm
