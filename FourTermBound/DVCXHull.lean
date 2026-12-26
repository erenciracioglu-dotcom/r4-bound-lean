module

public import FourTermBound.DVCXApprox
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
open scoped Pointwise
variable {m a b k : ℕ} {r C : ℝ} {H : Pencil a b m}

def shell (H : Pencil a b m) (k : ℕ) : Set (Coefs a b) := {x | Low (H x) k 1}

def hull (H : Pencil a b m) (k : ℕ) := convexHull ℝ (shell H k)

lemma hull_low {x : Coefs a b} (h : x ∈ hull H k) :
    Low (H x) ((a+b+1)*k) 1 := by
  obtain ⟨ι,hι,z,w,hz,hi,hw,hs,rfl⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hd := hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hd
  rw [map_sum]
  simp only [map_smul]
  exact (Low.average (fun i => H (z i)) w hw hs (fun i => hz ⟨i,rfl⟩)).weaken
    (Nat.mul_le_mul_right k hd) le_rfl

lemma hull_absorb (H : Pencil a b m) (k : ℕ) : Absorbent ℝ (hull H k) := by
  have hm : H ⁻¹' Metric.ball (0 : Hess m) 1 ∈ nhds (0 : Coefs a b) :=
    H.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact Metric.ball_mem_nhds _ zero_lt_one)
  apply (absorbent_nhds_zero hm).mono
  intro x hx
  apply subset_convexHull ℝ (shell H k)
  apply Low.small
  intro i j
  have ht : ‖H x‖ < 1 := by simpa only [Set.mem_preimage,Metric.mem_ball,dist_zero_right] using hx
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (H x i) j).trans ((norm_le_pi_norm (H x) i).trans ht.le)

lemma gauge_small {x : Coefs a b} (hr : 0 ≤ r) (h : Low (H x) k r) :
    gauge (hull H k) x ≤ r := by
  by_contra! hn
  obtain ⟨t,ht,ht'⟩ := exists_between hn
  have hp := hr.trans_lt ht
  apply ht'.not_ge
  apply gauge_le_of_mem hp.le
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne']
  apply subset_convexHull ℝ (shell H k)
  change Low (H _) k 1
  rw [map_smul]
  apply (h.scale t⁻¹).weaken le_rfl
  rw [abs_of_pos (by positivity : 0 < t⁻¹),inv_mul_le_iff₀ hp,mul_one]
  exact ht.le

end CX
end FourTerm
