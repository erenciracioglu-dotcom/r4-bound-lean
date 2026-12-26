module

public import FourTermBound.DVDRPlane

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

namespace Plane
variable (A : Plane a) {p q t : Vec a}

lemma crossing (h : A.Good d) (hpq : ∀ i, |p i-q i| ≤ r) (i : Fin a) (b : ℝ)
    (he : |A.solve p t i - b| ≤ |A.solve p t i - A.solve q t i|) :
    t ∈ window i (A.edge p b i) (d*r) := by
  have ht : A.second i * (t i - A.edge p b i) =
      -(A.slope i * (A.solve p t i - b)) := by
    rw [edge,mul_sub,mul_div_cancel₀ _ (h.other i),mul_sub (A.slope i),A.solve_eq h]
    ring
  have hv : |A.second i| * |t i - A.edge p b i| ≤ r := by
    rw [← abs_mul,ht,abs_neg,abs_mul]
    apply (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
    rw [← abs_mul,mul_sub,A.solve_eq h,A.solve_eq h,sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right]
    exact hpq i
  apply window_mem
  have hh := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ |A.second i|⁻¹)
  rw [inv_mul_cancel_left₀ (abs_ne_zero.mpr (h.other i))] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (h.gain' i) ((abs_nonneg _).trans (hpq i)))

lemma leave (h : A.Good d) (hpq : ∀ i, |p i-q i| ≤ r)
    (hp : DT.UnitBox (A.solve p t)) (hq : ¬ DT.UnitBox (A.solve q t)) :
    t ∈ A.bands p (d*r) := by
  unfold DT.UnitBox at hq
  push Not at hq
  obtain ⟨i,hi⟩ := hq
  obtain ⟨h₁,h₂⟩ := hp i
  by_cases hn : 0 ≤ A.solve q t i
  · right
    apply Set.mem_iUnion.mpr
    refine ⟨i,A.crossing h hpq i 1 ?_⟩
    rw [abs_of_nonpos (by linarith only [h₂])]
    exact (le_trans (by linarith only [hi hn]) (neg_le_abs (A.solve p t i - A.solve q t i)))
  left
  apply Set.mem_iUnion.mpr
  refine ⟨i,A.crossing h hpq i 0 ?_⟩
  rw [sub_zero,abs_of_nonneg h₁]
  exact le_trans (by linarith only [hn]) (le_abs_self (A.solve p t i - A.solve q t i))

end Plane
end DR
end FourTerm
