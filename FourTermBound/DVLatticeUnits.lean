module

public import FourTermBound.DVCoreProjection

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
namespace Lattice
open Module
variable {d n : ℕ} {P : Endo d} {x : V d} {h : Pt d}

namespace System
variable {r : ℕ} (F : System P n)


variable {v : ℝ}

def length (i) := ‖P (point (F.z i))‖
def factor (v : ℝ) (i) := F.length i / v

def embed (v : ℝ) : V n →ₗ[ℝ] V d :=
  ∑ i : Fin n, (LinearMap.proj i : Form n).smulRight
    ((F.factor v i)⁻¹ • P (point (F.z i)))

def coords (v : ℝ) : V d →ₗ[ℝ] V n :=
  LinearMap.pi fun i => (F.factor v i) • F.L i

def spanMap : V n →ₗ[ℝ] V d :=
  ∑ i : Fin n, (LinearMap.proj i : Form n).smulRight (point (F.z i))

lemma embed_def (q : V n) : F.embed v q =
    ∑ i, q i • ((F.factor v i)⁻¹ • P (point (F.z i))) := by
  simp only [embed,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]

lemma coords_def (x : V d) (i) : F.coords v x i = F.factor v i * F.L i x := rfl

lemma span_def (q : V n) : F.spanMap q = ∑ i, q i • point (F.z i) := by
  simp only [spanMap,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]

lemma span_unit (i) : F.spanMap (point (unit i)) = point (F.z i) := by
  rw [span_def]
  simp [point,unit,apply_ite,ite_smul]

lemma factor_pos (hv : 0 < v) (i : Fin n) : 0 < F.factor v i := div_pos (F.pos _) hv

lemma embed_coords (hv : 0 < v) (x : V d) : F.embed v (F.coords v x) = P x := by
  rw [embed_def,← F.full x]
  refine sum_congr rfl fun i _ => ?_
  rw [coords_def,smul_smul,mul_comm (F.factor v i),mul_assoc,
    mul_inv_cancel₀ (F.factor_pos hv i).ne',mul_one]

lemma coords_embed (hv : 0 < v) (hs : ∀ x, P (P x) = P x) (q : V n) :
    F.coords v (F.embed v q) = q := by
  funext i
  rw [coords_def,embed_def,map_sum]
  have he (j) : F.L i (P (point (F.z j))) = if i=j then 1 else 0 :=
    (F.equal _ (hs _)).trans (F.dual _ _)
  simp only [map_smul,smul_eq_mul,he]
  rw [sum_eq_single i]
  · simp only [↓reduceIte,mul_one]
    rw [mul_comm (q i),← mul_assoc,mul_inv_cancel₀ (F.factor_pos hv i).ne',one_mul]
  · intro j _ hj
    simp [Ne.symm hj]
  simp

lemma embed_unit (hv : 0 < v) (i : Fin n) : ‖F.embed v (point (unit i))‖ = v := by
  rw [embed_def]
  have he (j) : point (unit i) j = if j=i then 1 else 0 := by simp [point,unit,apply_ite]
  simp only [he,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,↓reduceIte]
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (F.factor_pos hv i)]
  change (F.length i/v)⁻¹ * F.length i = v
  have hp : 0 < F.length i := F.pos i
  field_simp

lemma coord_bound (hv : 0 < v) (x : V d) (i) :
    |F.coords v x i| ≤ cost d n * ‖P x‖ / v := by
  rw [coords_def,abs_mul,abs_of_pos (F.factor_pos hv i),factor,div_mul_eq_mul_div,
    mul_comm (F.length i)]
  exact div_le_div_of_nonneg_right (F.bound i x) hv.le

end System
end Lattice
end DL
end FourTerm
