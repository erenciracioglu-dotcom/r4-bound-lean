module

public import FourTermBound.DVNodeSample

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
namespace LinearMesh
open Cubes.Hat MeasureTheory Smoothing
variable {D a x y K : ℝ} {p : ℤ → ℝ} {s : Finset ℤ}

lemma line_area (hd : 0 < D) (k : ℤ) : (∫ x, line k (D*x)) = D⁻¹ := by
  have he (x : ℝ) : line k (D*x) = tent D⁻¹ (x+ -(k:ℝ)/D) := by
    rw [line,tent,div_inv_eq_mul,mul_comm (|_|),← abs_of_pos hd,
      ← abs_mul]
    simp only [abs_of_pos hd]
    congr 3
    field_simp
    ring
  simp_rw [he]
  rw [integral_add_right_eq_self,CX.integral_tent (inv_pos.mpr hd)]

lemma Sample.area (h : Sample D a p) : (∫ x, interpolate D p x) = 1 := by
  have hi (k : ℤ) : Integrable (fun x => line k (D*x)) := by
    by_contra he
    have hh := integral_undef he
    rw [line_area h.pos k] at hh
    exact (inv_ne_zero h.pos.ne') hh
  have hm (k : ℤ) (_ : k ∈ interval (3*D)) :
      Integrable (fun x => D*line k (D*x)*p k) := ((hi k).const_mul D).mul_const _
  simp_rw [h.weights]
  rw [integral_finsetSum _ hm,← h.total]
  apply sum_congr rfl
  intro i _
  rw [integral_mul_const,integral_const_mul,line_area h.pos,mul_inv_cancel₀ h.pos.ne',one_mul]

variable {ι : Type} [Fintype ι] {d : ι → ℝ} {w : ι → ℤ → ℝ}
def family (d : ι → ℝ) (w : ι → ℤ → ℝ) (i : ι) := interpolate (d i) (w i)

omit [Fintype ι] in
theorem nodes (h : ∀ i, Sample (d i) a (w i)) : Nodes (family d w) d a :=
  ⟨⟨fun i => (h i).nonneg,fun i => (h i).cap,fun i => (h i).lip,fun i => (h i).vanish⟩,
    fun i => (h i).pos,fun i => (h i).mass⟩

omit [Fintype ι] in
theorem normalized (h : ∀ i, Sample (d i) a (w i)) : Normalized (family d w) :=
  fun i => (h i).area

theorem at_nodes (h : ∀ i, Sample (d i) a (w i)) (x : ι → ℤ) :
    prob (family d w) d x = ∏ i, w i (x i) := by
  have he (i) : family d w i (scaled d x i) = d i*w i (x i) := (h i).val _
  simp only [prob,density,he,prod_mul_distrib]
  rw [mul_comm,mul_div_cancel_right₀ _ (prod_pos fun i _ => (h i).pos).ne']

end LinearMesh
end FiberSum
end FourTerm
