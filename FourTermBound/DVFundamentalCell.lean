module

public import FourTermBound.DVWholeIn

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory Cover Cover.Block
open scoped ENNReal

namespace Whole
variable {α ι γ σ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype γ]
  [DecidableEq γ] [Countable σ] {e : α ↪ ι} {R : Matrix α ι ℤ}
  {M : Matrix γ γ ℝ} {f : γ → (ι → ℝ) → ℝ}

variable {wt : σ → ℝ≥0∞} {X : σ → ι × γ → ℝ}

def packet (M : Matrix γ γ ℝ) (f : γ → (ι → ℝ) → ℝ) (x u : ι × γ → ℝ) :=
  |M.det|^Fintype.card ι * ∏ i, f i (take (action M u + x) i)

lemma packet_cont (M : Matrix γ γ ℝ) (hf : ∀ i, Continuous (f i)) (x : ι × γ → ℝ) :
    Continuous (packet M f x) := by
  have ha : Continuous (fun u : ι × γ → ℝ => action M u) := by
    unfold action
    fun_prop
  exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (hf i).comp ((continuous_take i).comp (ha.add continuous_const)))

theorem packet_mass (hm : M.det ≠ 0) (hf : ∀ i, Continuous (f i))
    (hn : ∀ i v, 0 ≤ f i v) (hp : ∀ i, ∫ v, f i v = 1) (x : ι × γ → ℝ) :
    (∫⁻ u, ENNReal.ofReal (packet M f x u)) = 1 := by
  have he : (∫ u, packet M f x u) = 1 := by
    unfold packet
    rw [integral_const_mul,separate_action hm x hf]
    simp_rw [hp]
    rw [prod_const_one,mul_one,mul_inv_cancel₀ (pow_pos (abs_pos.mpr hm) _).ne']
  have hi : Integrable (packet M f x) := by
    by_contra h
    rw [integral_undef h] at he
    exact zero_ne_one he
  have hh (u) : 0 ≤ packet M f x u :=
    mul_nonneg (by positivity) (prod_nonneg fun i _ => hn i _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hh),he,
    ENNReal.ofReal_one]

lemma shift_entry (M : Matrix γ γ ℝ) (f : γ → (ι → ℝ) → ℝ)
    (v x u : ι × γ → ℝ) (h : ι × γ → ℤ) :
    entry M f (v + action M u + x) h = packet M f (v+x) (u+lift h) := by
  unfold entry packet
  rw [act_add,show action M (lift h) + (v + action M u + x) =
    action M u + action M (lift h) + (v+x) by abel]

theorem mass_cell (hm : M.det ≠ 0) (hf : ∀ i, Continuous (f i))
    (hn : ∀ i v, 0 ≤ f i v) (hp : ∀ i, ∫ v, f i v = 1) (x : ι × γ → ℝ) :
    (∫⁻ u in cube (ι × γ), ∑' h, ENNReal.ofReal (packet M f x (u+lift h))) = 1 := by
  let g := fun u => ENNReal.ofReal (packet M f x u)
  have hg := ENNReal.continuous_ofReal.comp (packet_cont M hf x)
  have hj (h : ι × γ → ℤ) : AEMeasurable
      (fun u => ENNReal.ofReal (packet M f x (u+lift h))) (volume.restrict (cube (ι × γ))) :=
    (hg.comp (continuous_id.add continuous_const)).aemeasurable
  rw [lintegral_tsum hj]
  simpa only [zero_add] using (tiling 0 g).trans (packet_mass hm hf hn hp x)

theorem mass_total (hm : M.det ≠ 0) (hf : ∀ i, Continuous (f i))
    (hn : ∀ i v, 0 ≤ f i v) (hp : ∀ i, ∫ v, f i v = 1)
    (X : σ → ι × γ → ℝ) (wt : σ → ℝ≥0∞) (v : ι × γ → ℝ) :
    (∫⁻ u in cube (ι × γ), total M f X wt (v+action M u)) = ∑' s, wt s := by
  unfold total
  simp_rw [shift_entry]
  have hh (s) : Measurable (fun u => ∑' h : ι × γ → ℤ,
      ENNReal.ofReal (packet M f (v+X s) (u+lift h))) := by
    apply Measurable.tsum
    intro i
    exact (ENNReal.continuous_ofReal.comp
      ((packet_cont M hf _).comp (continuous_id.add continuous_const))).measurable
  have hj (s) : AEMeasurable (fun u => wt s * ∑' h : ι × γ → ℤ,
      ENNReal.ofReal (packet M f (v+X s) (u+lift h))) (volume.restrict (cube (ι × γ))) :=
    (measurable_const.mul (hh s)).aemeasurable
  rw [lintegral_tsum hj]
  refine tsum_congr fun s => ?_
  rw [lintegral_const_mul _ (hh s),mass_cell hm hf hn hp,mul_one]

end Whole
end FiberSum.Split
end FourTerm
