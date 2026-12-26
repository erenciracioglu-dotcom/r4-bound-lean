module

public import FourTermBound.DVFiberCells

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

variable {E : α → ℝ} {D : β → ℝ} {Y a δ : ℝ} {w : α → ℤ}
  {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}

variable {M : Matrix α α ℝ} {N N' : Matrix α β ℝ} {y y' : α → ℝ} {t t' : β → ℝ}

open MeasureTheory
variable {F : (β → ℝ) → ℝ}

lemma recovered (hd : ∀ i, 1 ≤ D i) (hF : ∀ t, F t ≠ 0 → ∀ i, |t i| ≤ 3) (t : β → ℝ) :
    (∑ x ∈ box D 5, (cell D x).indicator F t) = F t := by
  have hp := fun i => (zero_lt_one.trans_le (hd i))
  by_cases ht : F t = 0
  · exact (sum_eq_zero fun x _ => by simp [Set.indicator,ht]).trans ht.symm
  rw [sum_eq_single_of_mem (code D t) (code_small hd (hF t ht))]
  · exact Set.indicator_of_mem ((in_cell hp).mpr rfl) _
  exact fun x _ hx => Set.indicator_of_notMem (fun h => hx ((in_cell hp).mp h).symm) _

lemma to_cells (hd : ∀ i, 1 ≤ D i) (hF : ∀ t, F t ≠ 0 → ∀ i, |t i| ≤ 3)
    (hi : Integrable F) :
    (∫ t, F t) = ∑ x ∈ box D 5, ∫ t in cell D x, F t := by
  have hh (x) (_ : x ∈ box D 5) : Integrable ((cell D x).indicator F) :=
    hi.indicator (cell_meas _ _)
  have h := integral_finsetSum (box D 5) hh
  simp only [recovered hd hF,integral_indicator (cell_meas _ _)] at h
  exact h

lemma cell_error (hd : ∀ i, 0 < D i) (hi : Integrable F)
    (he : ∀ t ∈ cell D x, |F (scaled D x)-F t| ≤ δ) :
    |F (scaled D x)*(∏ i, D i)⁻¹ - ∫ t in cell D x, F t| ≤ δ*(∏ i, D i)⁻¹ := by
  have hh : IntegrableOn (fun _ => F (scaled D x)) (cell D x) volume :=
    integrableOn_const (cell_fin hd x).ne
  have hc : F (scaled D x)*(∏ i, D i)⁻¹ = ∫ _ in cell D x, F (scaled D x) := by
    rw [setIntegral_const,cell_real hd,smul_eq_mul,mul_comm]
  rw [hc,← integral_sub hh hi.integrableOn,← Real.norm_eq_abs,← cell_real hd x]
  exact norm_setIntegral_le_of_norm_le_const (cell_fin hd x)
    fun t ht => by simpa only [Real.norm_eq_abs] using he t ht

lemma mesh_error (hd : ∀ i, 1 ≤ D i) (hF : ∀ t, F t ≠ 0 → ∀ i, |t i| ≤ 3)
    (hi : Integrable F) (hδ : 0 ≤ δ)
    (he : ∀ x, ∀ t ∈ cell D x, |F (scaled D x)-F t| ≤ δ) :
    |(∑ x ∈ box D 3, F (scaled D x))/(∏ i, D i) - ∫ t, F t| ≤ 11^Fintype.card β*δ := by
  have hp := fun i => (zero_lt_one.trans_le (hd i))
  have hs : box D 3 ⊆ box D 5 := by
    intro x hx
    exact box_mem.mpr fun i => (box_mem.mp hx i).trans (by linarith only [hd i])
  have hm (x) (_ : x ∈ box D 5) (hx : x ∉ box D 3) : F (scaled D x) = 0 := by
    by_contra hh
    apply hx
    apply box_mem.mpr
    intro i
    have ht := hF (scaled D x) hh i
    rwa [scaled,abs_div,abs_of_pos (hp i),div_le_iff₀ (hp i)] at ht
  rw [sum_subset hs hm,div_eq_mul_inv,Finset.sum_mul,to_cells hd hF hi,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=box D 5) fun x _ => cell_error hp hi (he x)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (count_box hd) (mul_nonneg hδ
    (inv_nonneg.mpr (prod_pos fun i _ => hp i).le))).trans_eq
  have hh := (prod_pos (s:=univ) fun i _ => hp i).ne'
  field_simp

end FiberSum
end FourTerm
