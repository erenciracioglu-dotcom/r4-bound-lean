module

public import FourTermBound.DVBox
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.Round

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
variable {d n : ℕ}
abbrev V (d : ℕ) := Fin d → ℝ
abbrev Endo (d : ℕ) := V d →ₗ[ℝ] V d
abbrev Form (d : ℕ) := V d →ₗ[ℝ] ℝ


def point (h : Pt d) : V d := fun i => (h i : ℝ)
def unit (i : Fin d) : Pt d := fun j => if j=i then 1 else 0

lemma units (x : V d) : ∑ i, x i • point (unit i) = x := by
  funext j
  simp [Finset.sum_apply,Pi.smul_apply,point,unit,apply_ite]

lemma abs_coord (x : V d) (j : Fin d) : |x j| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm x j

def Gap (P : Endo d) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ h : Pt d, P (point h) ≠ 0 → s ≤ ‖P (point h)‖

structure Pivot (P : Endo d) where
  h : Pt d
  j : Fin d
  pos : 0 < ‖P (point h)‖
  full : |P (point h) j| = ‖P (point h)‖
  short : ∀ z : Pt d, P (point z) ≠ 0 → 3*‖P (point h)‖ ≤ 4*‖P (point z)‖

variable {P : Endo d}

lemma nonzero (hp : P ≠ 0) : ∃ z, P (point z) ≠ 0 := by
  by_contra! h
  apply hp
  apply LinearMap.ext
  intro x
  conv_lhs => rw [← units x]
  simp [map_sum,h]

theorem pivot (hp : P ≠ 0) (hg : Gap P) : Nonempty (Pivot P) := by
  let s := {a : ℝ | ∃ z, P (point z) ≠ 0 ∧ a = ‖P (point z)‖}
  obtain ⟨y,hy⟩ := nonzero hp
  have hn : s.Nonempty := ⟨_,y,hy,rfl⟩
  obtain ⟨c,hc,hg⟩ := hg
  have hb : ∀ a ∈ s, c ≤ a := by
    rintro _ ⟨z,hz,rfl⟩
    exact hg z hz
  have hs : 0 < sInf s := hc.trans_le (le_csInf hn hb)
  obtain ⟨_,⟨z,hz,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn (by linarith : sInf s < 4*sInf s/3)
  have ht := norm_pos_iff.mpr hz
  have hj : ∃ j, |P (point z) j| = ‖P (point z)‖ := by
    by_contra! hne
    apply lt_irrefl ‖P (point z)‖
    exact (pi_norm_lt_iff ht).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_ne (abs_coord _ _) (hne i)
  obtain ⟨j,hj⟩ := hj
  refine ⟨z,j,ht,hj,fun a ha => ?_⟩
  have hu : sInf s ≤ ‖P (point a)‖ := csInf_le ⟨c,hb⟩ ⟨a,ha,rfl⟩
  linarith only [hu,h]

end Lattice
end DL
end FourTerm
