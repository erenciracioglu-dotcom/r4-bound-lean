module

public import FourTermBound.DVJoinedTiles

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

variable [Fintype γ] [Fintype β]

variable {D : β → ℝ} {M : Matrix γ γ ℝ} (X : (β → ℤ) → γ → ℝ)
  {F : Pt a → Vec a → ℝ≥0∞}

def shifted (D : β → ℝ) (F : Pt a → Vec a → ι) (u : Pt a) (z : Vec a) :=
  billet e D F u (code D (last e z) + last e u) (first e z)

omit [Fintype γ] [Fintype β] in
lemma code_add (hd : ∀ i, 0 < D i) (l : β → ℤ) (y : β → ℝ) :
    code D (y + scaled D l) = code D y + l := by
  ext i
  simp only [FiberSum.code,Pi.add_apply,scaled,add_mul,div_mul_cancel₀ _ (hd i).ne',Int.floor_add_intCast]

omit [Fintype γ] in
lemma code_meas (hd : ∀ i, 0 < D i) : Measurable (code D) := by
  apply measurable_to_countable'
  intro l
  have he : code D ⁻¹' {l} = cell D l := Set.ext fun _ => (in_cell hd).symm
  rw [he]
  exact cell_meas _ _

omit [Fintype γ] in
lemma shifted_meas [MeasurableSpace ι] (hd : ∀ i, 0 < D i)
    {G : Pt a → Vec a → ι} (hg : ∀ x, Measurable (G x)) (u : Pt a) :
    Measurable (shifted e D G u) := by
  have hm : Measurable (Function.uncurry (billet e D G u)) :=
    measurable_from_prod_countable_right fun l => (hg (join e (first e u) l)).comp (join_meas e (scaled D l))
  have h₁ : Measurable (last e (ι:=ℝ)) :=
    Measurable.of_eval fun i => measurable_pi_apply (e (.inr i))
  have h₂ : Measurable (first e (ι:=ℝ)) :=
    Measurable.of_eval fun i => measurable_pi_apply (e (.inl i))
  exact hm.comp ((((code_meas hd).comp h₁).add measurable_const).prodMk h₂)

lemma shifted_integral (hd : ∀ i, 0 < D i) (hf : ∀ u, Measurable (F u)) (u : Pt a) :
    (∫⁻ z, shifted e D F u z) = ∫⁻ y, ∫⁻ x, billet e D F u (code D y) x := by
  rw [join_lintegral e (shifted_meas e hd hf u),
    ← lintegral_add_right_eq_self (fun y => ∫⁻ x, billet e D F u (code D y) x)
      (scaled D (last e u))]
  have hl (x : γ → ℝ) (y : β → ℝ) : last e (join e x y) = y :=
    funext (join_right e x y)
  have hr (x : γ → ℝ) (y : β → ℝ) : first e (join e x y) = x :=
    funext (join_left e x y)
  simp only [shifted,hl,hr,code_add hd]

end DL.Reindex
end FourTerm
