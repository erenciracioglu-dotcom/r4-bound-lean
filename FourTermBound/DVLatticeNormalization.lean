module

public import FourTermBound.DVLatticeUnits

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
variable {r : ℕ} {W : Kernel d}
  (F : System (perp W) n) (G : System F.core r) {v : ℝ}


def realCoords (v : ℝ) : V d →ₗ[ℝ] V r := (G.coords v).comp (project W)
def extra : V n →ₗ[ℝ] V d := -((perp W).comp F.spanMap)
def drift (v : ℝ) : V n →ₗ[ℝ] V r := -((F.realCoords G v).comp F.spanMap)

lemma real_mem (v : ℝ) (q : V r) : W.mem (G.embed v q) := by
  apply (perp_zero W).mp
  rw [embed_def,map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul,map_smul,F.cancel,smul_zero,smul_zero]

lemma left (hv : 0 < v) (q : V r) : F.realCoords G v (G.embed v q) = q := by
  rw [realCoords,LinearMap.comp_apply,fix W (F.real_mem G _ _),G.coords_embed hv F.core_sq]

lemma projection (hv : 0 < v) (x : V d) :
    G.embed v (F.realCoords G v x) = project W x := by
  rw [realCoords,LinearMap.comp_apply,G.embed_coords hv]
  exact F.core_fixed ((perp_zero W).mpr (inside W x))

lemma right (hv : 0 < v) (hx : W.mem x) :
    G.embed v (F.realCoords G v x) = x := (F.projection G hv _).trans (fix W hx)

lemma across (hv : 0 < v) (x : V d) :
    G.embed v (F.realCoords G v x) - x = F.extra (fun i => F.L i x) := by
  rw [projection _ _ hv,extra,LinearMap.neg_apply,LinearMap.comp_apply,span_def,
    map_sum]
  simp only [map_smul,F.full]
  rw [perp_def,neg_sub]

lemma along (v : ℝ) (x : V d) : F.realCoords G v x =
    (fun i => G.factor v i * G.L i x) - F.drift G v (fun i => F.L i x) := by
  have hc : F.realCoords G v (F.core x) = (fun i => G.factor v i * G.L i x) := by
    have hm := (perp_zero W).mp (F.cancel x)
    rw [realCoords,LinearMap.comp_apply,fix W hm]
    funext i
    rw [G.coords_def,G.equal i (F.core_sq _)]
  rw [← hc,core_def,map_sub,drift,LinearMap.neg_apply,LinearMap.comp_apply,span_def]
  abel

lemma norm_extra (i : Fin n) : ‖F.extra (point (unit i))‖ = F.length i := by
  rw [extra,LinearMap.neg_apply,LinearMap.comp_apply,span_unit,norm_neg,length]

lemma normal (i) (hx : W.mem x) : rowValue (F.row i) x = 0 := by
  rw [row_at,F.zero _ ((perp_zero W).mpr hx)]

lemma read_length (i : Fin n) (j : Fin d) :
    |(F.row i j:ℝ)| * F.length i ≤ cost d n * (d+2:ℝ) := by
  have hu : ‖point (unit j)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases h : k=j <;> simp [point,unit,h]
  have he : (F.row i j:ℝ) = F.L i (point (unit j)) := (F.integral _ _).choose_spec.symm
  rw [he]
  apply (F.bound _ _).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (cost_one _ _))
  exact (perp_bound W _).trans
    (mul_le_of_le_one_right (by positivity) hu)

lemma real_bound (hv : 0 < v) (hx : ∀ j, |x j| ≤ 2*v) (i : Fin r) :
    |F.realCoords G v x i| ≤ cost d r * (d+2:ℝ)^2 := by
  have hn : ‖x‖ ≤ 2*v := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun j => by rw [Real.norm_eq_abs];exact hx j
  apply (G.coord_bound hv (project W x) i).trans
  rw [F.core_fixed ((perp_zero W).mpr (inside W x)),div_le_iff₀ hv,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (cost_one _ _))
  apply ((project_bound W x).trans (mul_le_mul_of_nonneg_left hn (by positivity))).trans
  rw [show (d+1:ℝ)*(2*v) = (2*(d+1:ℝ))*v by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) d]) hv.le

end System
end Lattice
end DL
end FourTerm
