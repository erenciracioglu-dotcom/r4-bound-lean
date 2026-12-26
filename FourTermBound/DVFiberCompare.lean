module

public import FourTermBound.DVFiberPacking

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

variable {D : β → ℝ} {r : ℝ} {s : Finset (β → ℤ)} {v : β → ℤ}

variable {F : (β → ℤ) → ℝ} {δ : ℝ}

lemma Representatives.sum_eq (h : Representatives A B s)
    (hz : z ∈ lattice A B) (hD : ∀ i, (A.det.natAbs:ℝ) ≤ D i)
    (hF : ∀ x, x ∉ box D 3 → F x = 0) :
    ∑ x ∈ box D 3, F x =
      ∑ p ∈ allowedSet A B z D ×ˢ s, F (plus p) := by
  apply (sum_subset (h.contains hz hD) (f:=F) fun x _ hx => hF x hx).trans
  exact sum_image (h.unique D z)

lemma Representatives.error (h : Representatives A B s)
    (hz : z ∈ lattice A B) (hD : ∀ i, (A.det.natAbs:ℝ) ≤ D i)
    (hF : ∀ x, x ∉ box D 3 → F x = 0) (hδ : 0 ≤ δ)
    (he : ∀ x ∈ box D 4, ∀ v, (∀ i, |(v i:ℝ)| ≤ A.det.natAbs) → |F x-F (x+v)| ≤ δ) :
    |s.card * (∑ x ∈ allowedSet A B z D, F x) - ∑ x ∈ box D 3, F x| ≤
      (box D 5).card * δ := by
  have hc : s.card * (∑ x ∈ allowedSet A B z D, F x) =
      ∑ p ∈ allowedSet A B z D ×ˢ s, F p.1 := by
    rw [sum_product,mul_sum]
    simp
  rw [hc,h.sum_eq hz hD hF,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hi (p) (hp : p ∈ allowedSet A B z D ×ˢ s) :
      |F p.1-F (plus p)| ≤ δ := by
    obtain ⟨hx,hv⟩ := mem_product.mp hp
    exact he p.1 (mem_filter.mp hx).1 p.2 (h.size hv)
  apply (sum_le_sum hi).trans
  rw [sum_const,nsmul_eq_mul,card_product]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.count z hD)) hδ

/-- Direct finite comparison on the free mesh. The error has the
same lattice index factor as the main term, even when J is large. -/
theorem transport (hA : A.det ≠ 0) (hz : z ∈ lattice A B)
    (hD : ∀ i, (A.det.natAbs:ℝ) ≤ D i)
    (hF : ∀ x, x ∉ box D 3 → F x = 0) (hδ : 0 ≤ δ)
    (he : ∀ x ∈ box D 4, ∀ v, (∀ i, |(v i:ℝ)| ≤ A.det.natAbs) → |F x-F (x+v)| ≤ δ) :
    |A.det.natAbs * ((∑ x ∈ allowedSet A B z D, F x)/(∏ i, D i)) -
      (lattice A B).index * ((∑ x ∈ box D 3, F x)/(∏ i, D i))| ≤
      (lattice A B).index * (11^Fintype.card β * δ) := by
  obtain ⟨s,hs⟩ := shifts hA B
  have hd (i) : 1 ≤ D i := le_trans (by exact_mod_cast Int.natAbs_pos.mpr hA) (hD i)
  have hp : 0 < ∏ i, D i := prod_pos fun i _ => zero_lt_one.trans_le (hd i)
  have h := (hs.error hz hD hF hδ he).trans (mul_le_mul_of_nonneg_right (count_box hd) hδ)
  rw [← hs.cost,Nat.cast_mul,mul_comm (s.card:ℝ),mul_assoc,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (lattice A B).index)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h.trans_eq (by ring)

end FiberSum
end FourTerm
