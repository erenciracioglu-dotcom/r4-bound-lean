module

public import FourTermBound.DVSampledFiber
public import FourTermBound.DVIntegerFiber

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory
variable {α ι : Type} [Fintype α] [Fintype ι] (e : α ↪ ι)
  {a : ℝ} {w : ι → ℝ → ℝ} {H : (α → ℝ) → ℝ}

def unsplit : (α → ℝ) × (Free e → ℝ) ≃ᵐ (ι → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ Free e => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (order e))

lemma preserves : MeasurePreserving (unsplit e) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (order e)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : α ⊕ Free e => ℝ))

omit [Fintype ι] in
lemma unsplit_left (v : α → ℝ) (t : Free e → ℝ) (i : α) : unsplit e (v,t) (e i) = v i := by
  change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (order e))
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ Free e => ℝ)).symm (v,t)) (order e (.inl i)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

omit [Fintype ι] in
lemma unsplit_right (v : α → ℝ) (t : Free e → ℝ) (i : Free e) :
    unsplit e (v,t) (incl e i) = t i := by
  change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (order e))
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ Free e => ℝ)).symm (v,t)) (order e (.inr i)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

lemma volume_split (F : (ι → ℝ) → ℝ) (hf : Integrable F) :
    (∫ u, F u) = ∫ t, ∫ v, F (unsplit e (v,t)) := by
  have hi := ((preserves e).integrable_comp_emb (unsplit e).measurableEmbedding).mpr hf
  exact ((preserves e).integral_comp' F).symm.trans (integral_prod_symm _ hi)

lemma mul_real (M : Matrix α ι ℝ) (v : α → ℝ) (t : Free e → ℝ) :
    M.mulVec (unsplit e (v,t)) =
    (M.submatrix id e).mulVec v + (M.submatrix id (incl e)).mulVec t := by
  funext i
  have hm := ((order e).sum_comp (fun k => M i k*unsplit e (v,t) k)).symm.trans
    (Fintype.sum_sum_type _)
  change _ = (∑ k, M i (e k) * unsplit e (v,t) (e k)) +
    (∑ k, M i (incl e k) * unsplit e (v,t) (incl e k)) at hm
  simp only [unsplit_left,unsplit_right] at hm
  exact hm

lemma weight_real (v : α → ℝ) (t : Free e → ℝ) :
    density w (unsplit e (v,t)) = density (w ∘ e) v * density (w ∘ incl e) t := by
  have hm := ((order e).prod_comp (fun k => w k (unsplit e (v,t) k))).symm.trans
    (Fintype.prod_sum_type _)
  change _ = (∏ k, w (e k) (unsplit e (v,t) (e k))) *
    (∏ k, w (incl e k) (unsplit e (v,t) (incl e k))) at hm
  simp only [unsplit_left,unsplit_right] at hm
  exact hm

end FiberSum.Split
end FourTerm
