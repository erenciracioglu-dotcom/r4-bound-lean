module

public import FourTermBound.DVBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DG.Walk
variable {G : Type} [AddCommGroup G] {A B U S : Finset G}
  {x y z : G} {a b r s t ε : ℝ}

def near (A B : Finset G) (y : G) := A.filter fun x => x-y ∈ B
def degree (A B : Finset G) (y : G) : ℝ := (near A B y).card
def count (A B : Finset G) : ℝ := ∑ y ∈ A, degree A B y

lemma in_near : x ∈ near A B y ↔ x ∈ A ∧ x-y ∈ B := mem_filter

lemma near_sub (A B : Finset G) (y : G) : near A B y ⊆ A := filter_subset _ _

lemma degree_eq (A B : Finset G) (y : G) :
    degree A B y = ∑ x ∈ A, if x-y ∈ B then (1:ℝ) else 0 := by
  simp [degree,near]

lemma count_eq (A B : Finset G) :
    count A B = ∑ x ∈ A, ∑ y ∈ A, if x-y ∈ B then (1:ℝ) else 0 := by
  simp only [count,degree_eq]
  rw [sum_comm]

lemma across (A B : Finset G) (P : G → ℝ) (h : ∀ z, P z ≤ 1) (hr : 0 ≤ r)
    (hb : ∀ z, r ≤ P z → z ∈ B) :
    (∑ x ∈ A, ∑ y ∈ A, P (x-y)) ≤ count A B + r*(A.card:ℝ)^2 := by
  have ht (x y : G) : P (x-y) ≤ (if x-y ∈ B then (1:ℝ) else 0) + r := by
    split
    · exact (h _).trans (le_add_of_nonneg_right hr)
    next h' =>
      rw [zero_add]
      exact le_of_not_ge (fun hh => h' (hb _ hh))
  have hd := sum_le_sum (s:=A) fun x _ => sum_le_sum (s:=A) fun y _ => ht x y
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← count_eq] at hd
  exact hd.trans_eq (by ring)

end DG.Walk
end FourTerm
