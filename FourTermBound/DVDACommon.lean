module

public import FourTermBound.DVDAEdges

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

def common (A B : Finset G) (x z : G) := A.filter fun y => x-y ∈ B ∧ z-y ∈ B

lemma in_common : y ∈ common A B x z ↔ y ∈ A ∧ x-y ∈ B ∧ z-y ∈ B := mem_filter

def rare (A B : Finset G) (r : ℝ) (x z : G) := ((common A B x z).card:ℝ) < r
def bad (A B U : Finset G) (r : ℝ) (x : G) := U.filter fun z => rare A B r x z
def loss (A B U : Finset G) (r : ℝ) := ∑ x ∈ U, ((bad A B U r x).card:ℝ)

lemma loss_nonneg (A B U : Finset G) (r : ℝ) : 0 ≤ loss A B U r :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma loss_eq (A B U : Finset G) (r : ℝ) :
    loss A B U r = ∑ x ∈ U, ∑ z ∈ U, if rare A B r x z then (1:ℝ) else 0 := by
  simp [loss,bad]

def incident (A B : Finset G) (r : ℝ) (x z y : G) :=
  if x-y ∈ B ∧ z-y ∈ B ∧ rare A B r x z then (1:ℝ) else 0

lemma loss_near (A B : Finset G) (r : ℝ) (y : G) :
    loss A B (near A B y) r = ∑ x ∈ A, ∑ z ∈ A, incident A B r x z y := by
  rw [loss_eq,near,sum_filter]
  apply sum_congr rfl
  intro x _
  rw [sum_filter]
  by_cases hx : x-y ∈ B
  · rw [ite_eq_left hx]
    apply sum_congr rfl
    intro z _
    by_cases hz : z-y ∈ B <;> simp [incident,hx,hz]
  simp [incident,hx]

lemma one_pair (A B : Finset G) (hr : 0 ≤ r) (x z : G) :
    ∑ y ∈ A, incident A B r x z y ≤ r := by
  by_cases h : rare A B r x z
  · have he : ∑ y ∈ A, incident A B r x z y = ((common A B x z).card:ℝ) := by
      simp [incident,h,common]
    rw [he]
    exact le_of_lt h
  simpa [incident,h] using hr

lemma sum_loss (A B : Finset G) (hr : 0 ≤ r) :
    ∑ y ∈ A, loss A B (near A B y) r ≤ (A.card:ℝ)^2*r := by
  simp only [loss_near]
  rw [sum_comm]
  have ht (x) : ∑ y ∈ A, ∑ z ∈ A, incident A B r x z y ≤ A.card*r := by
    rw [sum_comm]
    exact (sum_le_sum (s:=A) fun z _ => one_pair A B hr x z).trans_eq
      (by rw [sum_const,nsmul_eq_mul])
  exact (sum_le_sum (s:=A) fun x _ => ht x).trans_eq
    (by rw [sum_const,nsmul_eq_mul,sq,mul_assoc])

end DG.Walk
end FourTerm
