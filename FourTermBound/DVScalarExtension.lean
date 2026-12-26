module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import FourTermBound.DVFinite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Envelope
variable {α X : Type} [PseudoMetricSpace X] (s : Finset α) (hs : s.Nonempty)
  (a : α → ℝ) (z : α → X) (P : α → Prop) (L : ℝ)

def cone (x : X) (i : α) := if P i then min 1 (a i + L * dist x (z i)) else 1

def value (x : X) := s.inf' hs (cone a z P L x)

lemma bound (hL : 0 ≤ L) (ha : ∀ i ∈ s, |a i| ≤ 1) (x : X) :
    |value s hs a z P L x| ≤ 1 := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_inf' hs (cone a z P L x)
  rw [value,e,cone]
  split
  · rw [abs_le]
    exact ⟨le_min (by norm_num) ((abs_le.mp (ha i hi)).1.trans
      (le_add_of_nonneg_right (mul_nonneg hL dist_nonneg))),min_le_left _ _⟩
  simp

lemma one_way (hL : 0 ≤ L) (x y : X) :
    value s hs a z P L x ≤ value s hs a z P L y + L * dist x y := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_inf' hs (cone a z P L y)
  rw [value,value,e]
  apply (inf'_le (cone a z P L x) hi).trans
  have h := mul_nonneg hL (dist_nonneg (x:=x) (y:=y))
  unfold cone
  split
  · rw [← min_add_add_right]
    apply le_min
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right h)
    · apply (min_le_right _ _).trans
      linarith only [mul_le_mul_of_nonneg_left (dist_triangle x y (z i)) hL]
  exact le_add_of_nonneg_right h

lemma regular (hL : 0 ≤ L) (x y : X) :
    |value s hs a z P L x - value s hs a z P L y| ≤ L * dist x y := by
  have h := one_way s hs a z P L hL y x
  rw [dist_comm y x] at h
  rw [abs_le]
  constructor <;> linarith only [h,one_way s hs a z P L hL x y]

lemma at_node (i : α) (hi : i ∈ s) (hP : P i) (ha : a i ≤ 1)
    (hc : ∀ j ∈ s, P j → |a i - a j| ≤ L * dist (z i) (z j)) :
    value s hs a z P L (z i) = a i := by
  unfold value
  apply le_antisymm
  · apply (inf'_le _ hi).trans
    simp [cone,hP,ha]
  apply le_inf'
  intro j hj
  unfold cone
  split
  next h =>
    exact le_min ha (by linarith only [(abs_le.mp (hc j hj h)).2])
  exact ha

end Envelope
end FourTerm
