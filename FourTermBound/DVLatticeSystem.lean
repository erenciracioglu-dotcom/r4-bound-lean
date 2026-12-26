module

public import FourTermBound.DVLatticeGap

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

def cost (d n : ℕ) : ℝ := (6*(d:ℝ)+6)^n

lemma cost_one (d n) : 1 ≤ cost d n :=
  one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) d] : 1 ≤ 6*(d:ℝ)+6)

lemma cost_step (hd : n ≤ d) : 1 + n*(6*cost d n) ≤ cost d (n+1) := by
  have hc := cost_one d n
  have hn := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd : (n:ℝ) ≤ d)
    (zero_le_one.trans hc)
  rw [show cost d (n+1) = cost d n * (6*(d:ℝ)+6) by rw [cost,cost,pow_succ]]
  linarith only [hc,hn]

lemma cost_six (d n) : 6 * cost d n ≤ cost d (n+1) := by
  rw [cost,cost,pow_succ,mul_comm 6]
  exact mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α:=ℝ) d]) (by positivity)

/-- Integral coordinates on the image of the grid under P. -/
structure System (P : Endo d) (n : ℕ) where
  z : Fin n → Pt d
  L : Fin n → Form d
  pos : ∀ i, 0 < ‖P (point (z i))‖
  dual : ∀ i j, L i (point (z j)) = if i=j then 1 else 0
  full : ∀ x : V d, ∑ i, L i x • P (point (z i)) = P x
  integral : ∀ i h, ∃ a : ℤ, L i (point h) = (a:ℝ)
  bound : ∀ i x, |L i x| * ‖P (point (z i))‖ ≤ cost d n * ‖P x‖

namespace System
variable (F : System P n)

lemma zero (i) (hx : P x = 0) : F.L i x = 0 := by
  have h := F.bound i x
  rw [hx,norm_zero,mul_zero] at h
  by_contra hn
  exact (not_lt.mpr h) (mul_pos (abs_pos.mpr hn) (F.pos i))

lemma equal (i) {y : V d} (h : P x = P y) : F.L i x = F.L i y := by
  have h0 := F.zero i (show P (x-y) = 0 by rw [map_sub,h,sub_self])
  rwa [map_sub,sub_eq_zero] at h0

def rest (u : Fin n → Pt d) : Endo d :=
  LinearMap.id - ∑ i, (F.L i).smulRight (point (u i))

lemma rest_def (u : Fin n → Pt d) (x : V d) :
    F.rest u x = x - ∑ i, F.L i x • point (u i) := by
  simp only [rest,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply,
    LinearMap.smulRight_apply]

lemma rest_integer (u : Fin n → Pt d) (h : Pt d) :
    ∃ z : Pt d, F.rest u (point h) = point z := by
  choose b hb using fun i => F.integral i h
  refine ⟨fun j => h j - ∑ i, b i * u i j,?_⟩
  rw [rest_def]
  funext j
  simp only [hb,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [point,Int.cast_sub,Int.cast_sum,Int.cast_mul]

lemma kill (u : Fin n → Pt d) (hu : ∀ i, P (point (u i)) = P (point (F.z i))) (x : V d) :
    P (F.rest u x) = 0 := by
  simp only [rest_def,map_sub,map_sum,map_smul,hu,F.full,sub_self]

lemma at_z (u : Fin n → Pt d) (hu : ∀ i, P (point (u i)) = P (point (F.z i))) (j) :
    F.rest u (point (u j)) = 0 := by
  rw [rest_def]
  have he (i) : F.L i (point (u j)) = if i=j then 1 else 0 :=
    (F.equal i (hu j)).trans (F.dual i j)
  simp [he,ite_smul]

end System
end Lattice
end DL
end FourTerm
